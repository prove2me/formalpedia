-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineSlab_ge_expFloor_of_nonpositive_resolver_pde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:38:55.236721+00:00
-- url     : https://prove2.me/submissions/b1db1761-e20a-49ff-a5b7-55c8d4dec406

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_75.hex_33.Def_Chemotaxis_Paper1_UniformTwoSidedConvergence
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Definitions.hex_87.hex_c6.Def_Chemotaxis_Paper1_WholeLineCauchySpaceTimeMaximum
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Mirror of `Psi_le_const_general_of_nonneg_le`: a continuous input pinched
in `[c, M]` has resolvent bounded below by `(μ/l)·c`. -/
theorem Psi_ge_const_general_of_nonneg_le
    {u : ℝ → ℝ} {l mu c M : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hu_cont : Continuous u)
    (huM : ∀ y, u y ≤ M)
    (hcu : ∀ y, c ≤ u y) (x : ℝ) :
    (mu / l) * c ≤ Psi u l mu x := by
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y => hc.trans (hcu y)
  have hiu :
      MeasureTheory.Integrable
        (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y) :=
    psi_kernel_mul_bounded_integrable hl hM
      (fun y => by
        rw [abs_of_nonneg (hu_nonneg y)]
        exact huM y)
      x hu_cont.aestronglyMeasurable
  have hic :
      MeasureTheory.Integrable
        (fun y =>
          Real.exp (-Real.sqrt l * |x - y|) * (fun _ : ℝ => c) y) :=
    psi_kernel_mul_bounded_integrable hl hc
      (fun _ => by simp [abs_of_nonneg hc])
      x aestronglyMeasurable_const
  calc
    (mu / l) * c = Psi (fun _ : ℝ => c) l mu x :=
      (Psi_const_general hl x).symm
    _ ≤ Psi u l mu x := Psi_mono hl hmu (fun y => hcu y) x hic hiu
/-- Mirror of `frozenElliptic_le_of_rpow_le`: if the `γ`-power of a bounded
continuous nonnegative input is bounded below by `c ≥ 0`, so is the frozen
elliptic resolver. -/
theorem frozenElliptic_ge_of_rpow_ge
    (p : CMParams) {u : ℝ → ℝ} {c M : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hu_cont : Continuous u)
    (_hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_rpow_le : ∀ x, (u x) ^ p.γ ≤ M)
    (hu_rpow_ge : ∀ x, c ≤ (u x) ^ p.γ) (x : ℝ) :
    c ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  have hγ : 0 ≤ p.γ := by linarith [p.hγ]
  have h := Psi_ge_const_general_of_nonneg_le one_pos one_pos hM hc
    (hu_cont.rpow_const (fun _ => Or.inr hγ))
    hu_rpow_le hu_rpow_ge x
  simpa using h
theorem wholeLineCauchyExpFloor_zero (c lam : ℝ) :
    wholeLineCauchyExpFloor c lam 0 = c := by
  simp [wholeLineCauchyExpFloor]
theorem wholeLineCauchyExpFloor_hasDerivAt (c lam t : ℝ) :
    HasDerivAt (wholeLineCauchyExpFloor c lam)
      (-((c - 1) * lam * Real.exp (-(lam * t)))) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)))
      (-lam * Real.exp (-(lam * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(lam * s)) (-lam) t := by
      have hsimpa := ((hasDerivAt_id t).const_mul lam).neg; simp only [id_eq, mul_one] at hsimpa ⊢;
      exact hsimpa
    simpa [mul_comm] using hlin.exp
  have h := (hasDerivAt_const t (1 : ℝ)).add (hexp.const_mul (c - 1))
  convert h using 1 <;> (try rfl)
  ring
theorem wholeLineCauchyExpFloor_le_one
    {c lam : ℝ} (hc : c ≤ 1) (t : ℝ) :
    wholeLineCauchyExpFloor c lam t ≤ 1 := by
  unfold wholeLineCauchyExpFloor
  have hmul : (c - 1) * Real.exp (-(lam * t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpFloor_ge
    {c lam t : ℝ} (hc : c ≤ 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    c ≤ wholeLineCauchyExpFloor c lam t := by
  have hexp : Real.exp (-(lam * t)) ≤ 1 := by
    simpa using
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold wholeLineCauchyExpFloor
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hexp)]
theorem wholeLineCauchyExpFloor_pos
    {c lam t : ℝ} (hc0 : 0 < c) (hc : c ≤ 1) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) :
    0 < wholeLineCauchyExpFloor c lam t :=
  lt_of_lt_of_le hc0 (wholeLineCauchyExpFloor_ge hc hlam ht)
/-- The floor subsolution arithmetic: for `α ≥ 1` and `0 < λ ≤ c ≤ B ≤ 1`,
the relaxation drift `λ (1 - B)` is dominated by the logistic reaction
`B (1 - B^α)`.  This is the inequality the naive rate-1 mirror of the
ceiling gets WRONG (it fails at `α = 1`). -/
theorem expFloor_reaction_dominates
    {α c lam B : ℝ} (hα : 1 ≤ α) (hlam : 0 < lam) (hlamc : lam ≤ c)
    (hcB : c ≤ B) (hB1 : B ≤ 1) :
    lam * (1 - B) ≤ B * (1 - B ^ α) := by
  have hB0 : 0 < B := lt_of_lt_of_le hlam (hlamc.trans hcB)
  have hpow : B ^ α ≤ B := by
    calc B ^ α ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hB0 hB1 hα
    _ = B := Real.rpow_one B
  have h1 : lam * (1 - B) ≤ B * (1 - B) := by
    have h1B : 0 ≤ 1 - B := by linarith
    exact mul_le_mul_of_nonneg_right (hlamc.trans hcB) h1B
  have h2 : B * (1 - B) ≤ B * (1 - B ^ α) := by
    apply mul_le_mul_of_nonneg_left _ hB0.le
    linarith
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The weighted drift on a bounded slice is controlled by the absolute
spatial derivative of the weighted floor gap. -/
 theorem weightedExpFloorDrift_le
    (p : CMParams) {u q : ℝ → ℝ} {A E x : ℝ}
    (hA0 : 0 ≤ A) (hE0 : 0 < E) (hsliceCont : Continuous u)
    (hnonneg : ∀ y, 0 ≤ u y) (hupper : ∀ y, u y ≤ A)
    (hd1abs : |deriv q x| = E * |deriv u x|) :
    E * (p.χ * (p.m * (u x) ^ (p.m - 1) * deriv u x *
      deriv (frozenElliptic p u) x)) ≤
        (|p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ) * |deriv q x| := by
  have hu0 := hnonneg x
  have huA := hupper x
  have hsliceC : IsCUnifBdd u := by
    refine ⟨hsliceCont, ⟨A, ?_⟩⟩
    intro y
    rw [abs_of_nonneg (hnonneg y)]
    exact hupper y
  have hvA : frozenElliptic p u x ≤ A ^ p.γ := by
    apply frozenElliptic_le_of_rpow_le p
      (Real.rpow_nonneg hA0 p.γ) hsliceCont hnonneg
    intro y
    exact Real.rpow_le_rpow (hnonneg y) (hupper y)
      (zero_le_one.trans p.hγ)
  have hvxA : |deriv (frozenElliptic p u) x| ≤ A ^ p.γ :=
    (frozenElliptic_deriv_abs_le p hsliceC hnonneg x).trans hvA
  have humA : (u x) ^ (p.m - 1) ≤ A ^ (p.m - 1) :=
    Real.rpow_le_rpow hu0 huA (sub_nonneg.mpr p.hm)
  calc
    E * (p.χ * (p.m * (u x) ^ (p.m - 1) *
          deriv u x *
          deriv (frozenElliptic p u) x))
        ≤ |E * (p.χ * (p.m * (u x) ^ (p.m - 1) *
          deriv u x *
          deriv (frozenElliptic p u) x))| := le_abs_self _
    _ = |p.χ| * p.m * (u x) ^ (p.m - 1) *
          |deriv q x| *
          |deriv (frozenElliptic p u) x| := by
      rw [hd1abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos hE0,
        abs_of_nonneg (zero_le_one.trans p.hm),
        abs_of_nonneg (Real.rpow_nonneg hu0 _)]
      ring
    _ ≤ (|p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ) * |deriv q x| := by
      have hcoef0 : 0 ≤ |p.χ| * p.m :=
        mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm)
      have hqx0 : 0 ≤ |deriv q x| := abs_nonneg _
      have huv :
          (u x) ^ (p.m - 1) *
              |deriv (frozenElliptic p u) x| ≤
            A ^ (p.m - 1) * A ^ p.γ :=
        mul_le_mul humA hvxA (abs_nonneg _)
          (Real.rpow_nonneg hA0 _)
      calc
        |p.χ| * p.m * (u x) ^ (p.m - 1) *
              |deriv q x| *
              |deriv (frozenElliptic p u) x|
            = (|p.χ| * p.m) *
                |deriv q x| *
                ((u x) ^ (p.m - 1) *
                  |deriv (frozenElliptic p u) x|) := by ring
        _ ≤ (|p.χ| * p.m) *
                |deriv q x| *
                (A ^ (p.m - 1) * A ^ p.γ) :=
          mul_le_mul_of_nonneg_left huv (mul_nonneg hcoef0 hqx0)
        _ = |p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ *
                |deriv q x| := by ring
/-- Damping by one more than the reaction Lipschitz bound gives a strict
linear decrease on the positive side of the floor gap. -/
 theorem dampedExpFloorReaction_le (k r b : ℝ) (h : r ≤ k * |b|) :
    r - (k + 1) * b ≤ (k + (k + 1)) * max (-b) 0 - max b 0 := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_right (neg_nonpos.mpr hb), max_eq_left hb]
    rw [abs_of_nonneg hb] at h
    linarith
  · have hbneg : b < 0 := lt_of_not_ge hb
    rw [max_eq_left (neg_nonneg.mpr hbneg.le), max_eq_right hbneg.le]
    rw [abs_of_nonpos hbneg.le] at h
    linarith
/-- Assemble the weighted scalar evolution inequality from the drift, resolver,
and damped reaction bounds. -/
 theorem weightedExpFloorEvolution_le
    {e a u d χ g c r D b driftBound chemBound reactionBound : ℝ}
    (hpde : u = d - χ * (g + c) + r)
    (hdrift : e * (χ * g) ≤ driftBound)
    (hchem : e * (χ * c) ≤ chemBound)
    (hreaction : e * (a - r) - D * b ≤ reactionBound) :
    e * (a - u) - D * b ≤ -e * d + driftBound + (chemBound + reactionBound) := by
  rw [hpde]
  calc
    e * (a - (d - χ * (g + c) + r)) - D * b =
        -e * d + e * (χ * g) + (e * (χ * c) + (e * (a - r) - D * b)) := by
      ring
    _ ≤ _ := add_le_add (add_le_add le_rfl hdrift) (add_le_add hchem hreaction)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) (hχ : p.χ ≤ 0)
    {T C lam A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hC1 : C ≤ 1) (hα : 1 ≤ p.α)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ u t x)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, C ≤ u 0 x)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y)
        (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => u s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x -
          p.χ *
            (p.m * (u t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => u t y) x *
                deriv (frozenElliptic p (u t)) x +
              (u t x) ^ p.m *
                (frozenElliptic p (u t) x - (u t x) ^ p.γ)) +
          reactionFun p.α (u t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      wholeLineCauchyExpFloor C lam t ≤ u t x := by
  let B : ℝ → ℝ := wholeLineCauchyExpFloor C lam
  have hA0 : 0 ≤ A := by
    linarith [hnonneg 0 ⟨le_rfl, hT.le⟩ 0,
      hupper 0 ⟨le_rfl, hT.le⟩ 0]
  let R : ℝ := A + 1
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  let Kreact : ℝ := reactionLip p.α R
  have hKreact : 0 ≤ Kreact := reactionLip_nonneg p.hα hR0
  let D : ℝ := Kreact + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let E : ℝ → ℝ := fun t => Real.exp (-(D * t))
  let F : ℝ → ℝ := fun t => Real.exp (D * t)
  let q : ℝ → ℝ → ℝ := fun t x => E t * (B t - u t x)
  have hBge : ∀ t ∈ Set.Icc (0 : ℝ) T, C ≤ B t := by
    intro t ht
    exact wholeLineCauchyExpFloor_ge hC1 hlam.le ht.1
  have hB1 : ∀ t, B t ≤ 1 := by
    intro t
    exact wholeLineCauchyExpFloor_le_one hC1 t
  have hB0 : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < B t := by
    intro t ht
    exact wholeLineCauchyExpFloor_pos
      (lt_of_lt_of_le hlam hlamC) hC1 hlam.le ht.1
  have hE0 : ∀ t, 0 < E t := fun t => Real.exp_pos _
  have hEF : ∀ t, E t * F t = 1 := by
    intro t
    dsimp [E, F]
    rw [← Real.exp_add]
    ring_nf
    simp
  have hFq : ∀ t x, F t * q t x = B t - u t x := by
    intro t x
    dsimp [q]
    rw [← mul_assoc, mul_comm (F t) (E t), hEF]
    simp
  have hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2) := by
    have hBcont : Continuous B := by
      exact continuous_const.add
                (continuous_const.mul
                  (Real.continuous_exp.comp
                    (continuous_const.mul continuous_id).neg))
    have hEcont : Continuous E := by
      dsimp [E]
      fun_prop
    exact (hEcont.comp continuous_fst).mul
      ((hBcont.comp continuous_fst).sub hcont)
  have hupperq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, q t x ≤ 1 := by
    intro t ht x
    have hEt : E t ≤ 1 := by
      dsimp [E]
      simpa using Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hD.le ht.1))
    have hw1 : B t - u t x ≤ 1 := by
      linarith [hB1 t, hnonneg t ht x]
    calc
      q t x = E t * (B t - u t x) := rfl
      _ ≤ E t * 1 := mul_le_mul_of_nonneg_left hw1 (hE0 t).le
      _ ≤ 1 := by simpa using hEt
  have hinitq : ∀ x, q 0 x ≤ 0 := by
    intro x
    simpa [q, E, B, wholeLineCauchyExpFloor_zero] using
      sub_nonpos.mpr (hinit x)
  have hBderiv : ∀ t, HasDerivAt B (lam * (1 - B t)) t := by
    intro t
    convert wholeLineCauchyExpFloor_hasDerivAt C lam t using 1
    all_goals (simp [B, wholeLineCauchyExpFloor]; ring)
  have hEderiv : ∀ t, HasDerivAt E (-D * E t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -(D * s)) (-D) t := by
      have hsimpa := ((hasDerivAt_id t).const_mul D).neg; simp only [id_eq, mul_one] at hsimpa ⊢;
      exact hsimpa
    simpa [E, mul_comm] using hlin.exp
  have hdtq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (E t * (lam * (1 - B t) - deriv (fun s : ℝ => u s x) t) -
          D * q t x) t := by
    intro t x ht
    have hw := (hBderiv t).sub (htime (t := t) (x := x) ht)
    convert (hEderiv t).mul hw using 1 <;> (try rfl)
    all_goals (dsimp [q]; ring)
  have htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t := by
    intro t x ht
    exact (hdtq ht).differentiableAt.hasDerivAt
  have hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x := by
    intro t x ht
    have hd :=
      ((hspace1 (t := t) (x := x) ht).const_sub (B t)).const_mul (E t)
    simpa [q] using hd.differentiableAt.hasDerivAt
  have hderivq : ∀ t,
      (fun y : ℝ => deriv (fun z : ℝ => q t z) y) =
        fun y : ℝ => -E t * deriv (fun z : ℝ => u t z) y := by
    intro t
    funext y
    simp [q, deriv_const_sub]
  have hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x := by
    intro t x ht
    rw [hderivq]
    exact ((hspace2 (t := t) (x := x) ht).const_mul
      (-E t)).differentiableAt.hasDerivAt
  let L : ℝ := wholeLineSlabSup T q
  let K : ℝ := |p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ
  let Kchem : ℝ := (-p.χ) * A ^ p.m * rpowLip p.γ A
  let G : ℝ → ℝ := fun r =>
    Kchem * (L - r) + (Kreact + D) * max (-r) 0 - max r 0
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm))
        (Real.rpow_nonneg hA0 _))
      (Real.rpow_nonneg hA0 _)
  have hKchem : 0 ≤ Kchem := by
    dsimp [Kchem]
    exact mul_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hA0 _))
      (rpowLip_nonneg p.hγ hA0)
  have hGcont : Continuous G := by
    dsimp [G]
    fun_prop
  have hGstrict : 0 < wholeLineSlabSup T q →
      G (wholeLineSlabSup T q) < 0 := by
    intro hL
    have hL0 : 0 ≤ L := hL.le
    have hnegL : -L ≤ 0 := neg_nonpos.mpr hL0
    dsimp [G]
    rw [max_eq_right hnegL, max_eq_left hL0]
    simp [L]
    simpa [L] using (neg_neg_iff_pos.mpr hL)
  have hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => q s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          K * |deriv (fun y : ℝ => q t y) x| + G (q t x) := by
    intro t x ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hu0 : 0 ≤ u t x := hnonneg t htIcc x
    have huA : u t x ≤ A := hupper t htIcc x
    have hEt0 : 0 < E t := hE0 t
    have hFt0 : 0 < F t := Real.exp_pos _
    have hqL : q t x ≤ L :=
      le_wholeLineSlabSup hT.le hupperq htIcc x
    have hLq0 : 0 ≤ L - q t x := sub_nonneg.mpr hqL
    have hsliceCont : Continuous (u t) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hd1 : deriv (fun y : ℝ => q t y) x =
        -E t * deriv (fun y : ℝ => u t y) x := by
      change (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x = _
      rw [hderivq]
    have hd1abs : |deriv (fun y : ℝ => q t y) x| =
        E t * |deriv (fun y : ℝ => u t y) x| := by
      rw [hd1, abs_mul, abs_neg, abs_of_pos hEt0]
    have hdrift :
        E t * (p.χ * (p.m * (u t x) ^ (p.m - 1) *
            deriv (fun y : ℝ => u t y) x *
            deriv (frozenElliptic p (u t)) x)) ≤
          K * |deriv (fun y : ℝ => q t y) x| :=
      weightedExpFloorDrift_le p hA0 hEt0 hsliceCont
        (hnonneg t htIcc) (hupper t htIcc) hd1abs
    let a : ℝ := max (B t - F t * L) 0
    have ha0 : 0 ≤ a := by dsimp [a]; exact le_max_right _ _
    have hau : ∀ y, a ≤ u t y := by
      intro y
      have hqyL : q t y ≤ L :=
        le_wholeLineSlabSup hT.le hupperq htIcc y
      have hFqy : F t * q t y ≤ F t * L :=
        mul_le_mul_of_nonneg_left hqyL hFt0.le
      have hbase : B t - F t * L ≤ u t y := by
        rw [hFq] at hFqy
        linarith
      exact max_le hbase (hnonneg t htIcc y)
    have haA : a ≤ A := (hau 0).trans (hupper t htIcc 0)
    have hva : a ^ p.γ ≤ frozenElliptic p (u t) x := by
      apply frozenElliptic_ge_of_rpow_ge p
        (Real.rpow_nonneg hA0 p.γ) (Real.rpow_nonneg ha0 p.γ)
        hsliceCont (hnonneg t htIcc)
      · intro y
        exact Real.rpow_le_rpow (hnonneg t htIcc y) (hupper t htIcc y)
          (zero_le_one.trans p.hγ)
      · intro y
        exact Real.rpow_le_rpow ha0 (hau y) (zero_le_one.trans p.hγ)
    have hua : u t x - a ≤ F t * (L - q t x) := by
      have hbase : B t - F t * L ≤ a := by
        dsimp [a]
        exact le_max_left _ _
      have hx := hFq t x
      linarith
    have hpowdiff : (u t x) ^ p.γ - a ^ p.γ ≤
        rpowLip p.γ A * (F t * (L - q t x)) := by
      have hpoword : a ^ p.γ ≤ (u t x) ^ p.γ :=
        Real.rpow_le_rpow ha0 (hau x) (zero_le_one.trans p.hγ)
      have hLip := (rpow_m_lipschitz_on_Icc
        (m := p.γ) (M := A) p.hγ hA0).dist_le_mul
          (u t x) ⟨hu0, huA⟩ a ⟨ha0, haA⟩
      rw [Real.coe_toNNReal _ (rpowLip_nonneg p.hγ hA0)] at hLip
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpoword),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hau x))] at hLip
      exact hLip.trans (mul_le_mul_of_nonneg_left hua
        (rpowLip_nonneg p.hγ hA0))
    have humpA : (u t x) ^ p.m ≤ A ^ p.m :=
      Real.rpow_le_rpow hu0 huA (zero_le_one.trans p.hm)
    have hchem :
        E t * (p.χ * ((u t x) ^ p.m *
            (frozenElliptic p (u t) x - (u t x) ^ p.γ))) ≤
          Kchem * (L - q t x) := by
      have hcoef0 : 0 ≤ (-p.χ) * (u t x) ^ p.m :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hu0 _)
      have hpow0 : 0 ≤ (u t x) ^ p.γ - a ^ p.γ :=
        sub_nonneg.mpr (Real.rpow_le_rpow ha0 (hau x)
          (zero_le_one.trans p.hγ))
      have hLip0 : 0 ≤ rpowLip p.γ A := rpowLip_nonneg p.hγ hA0
      calc
        E t * (p.χ * ((u t x) ^ p.m *
              (frozenElliptic p (u t) x - (u t x) ^ p.γ)))
            = E t * (((-p.χ) * (u t x) ^ p.m) *
                ((u t x) ^ p.γ - frozenElliptic p (u t) x)) := by ring
        _ ≤ E t * (((-p.χ) * (u t x) ^ p.m) *
                ((u t x) ^ p.γ - a ^ p.γ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sub_le_sub_left hva _) hcoef0)
            hEt0.le
        _ ≤ E t * (((-p.χ) * A ^ p.m) *
                ((u t x) ^ p.γ - a ^ p.γ)) := by
          have hcoefA : (-p.χ) * (u t x) ^ p.m ≤
              (-p.χ) * A ^ p.m :=
            mul_le_mul_of_nonneg_left humpA (by linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoefA hpow0) hEt0.le
        _ ≤ E t * (((-p.χ) * A ^ p.m) *
                (rpowLip p.γ A * (F t * (L - q t x)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpowdiff
              (mul_nonneg (by linarith) (Real.rpow_nonneg hA0 _)))
            hEt0.le
        _ = Kchem * (L - q t x) := by
          dsimp [Kchem]
          calc
            E t * (-p.χ * A ^ p.m *
                (rpowLip p.γ A * (F t * (L - q t x)))) =
                (E t * F t) *
                  ((-p.χ) * A ^ p.m * rpowLip p.γ A *
                    (L - q t x)) := by ring
            _ = (-p.χ) * A ^ p.m * rpowLip p.γ A *
                  (L - q t x) := by rw [hEF]; ring
    have hBsub : lam * (1 - B t) ≤ reactionFun p.α (B t) := by
      simpa [reactionFun] using expFloor_reaction_dominates hα hlam hlamC
        (hBge t htIcc) (hB1 t)
    have hBtR : B t ≤ R := (hB1 t).trans (by dsimp [R]; linarith)
    have huR : u t x ≤ R := huA.trans (by dsimp [R]; linarith)
    have hLip := (reaction_lipschitz_on_Icc
      (a := p.α) (M := R) p.hα hR0).dist_le_mul
        (B t) ⟨(hB0 t htIcc).le, hBtR⟩ (u t x) ⟨hu0, huR⟩
    rw [Real.coe_toNNReal _ (reactionLip_nonneg p.hα hR0)] at hLip
    have hreaction0 :
        E t * (lam * (1 - B t) - reactionFun p.α (u t x)) ≤
          Kreact * |q t x| := by
      have hdiff : reactionFun p.α (B t) - reactionFun p.α (u t x) ≤
          Kreact * |B t - u t x| := by
        have habs := (le_abs_self
          (reactionFun p.α (B t) - reactionFun p.α (u t x))).trans hLip
        simpa [Real.dist_eq, Kreact] using habs
      have hraw : lam * (1 - B t) - reactionFun p.α (u t x) ≤
          Kreact * |B t - u t x| := by linarith
      have hscaled := mul_le_mul_of_nonneg_left hraw hEt0.le
      have habsq : |q t x| = E t * |B t - u t x| := by
        rw [show q t x = E t * (B t - u t x) from rfl,
          abs_mul, abs_of_pos hEt0]
      rw [habsq]
      nlinarith
    have hreaction :
        E t * (lam * (1 - B t) - reactionFun p.α (u t x)) -
            D * q t x ≤
          (Kreact + D) * max (-(q t x)) 0 - max (q t x) 0 :=
      dampedExpFloorReaction_le Kreact _ (q t x) hreaction0
    have hdt : deriv (fun s : ℝ => q s x) t =
        E t * (lam * (1 - B t) - deriv (fun s : ℝ => u s x) t) -
          D * q t x := (hdtq ht).deriv
    have hd2 : deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x =
        -E t * deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x := by
      rw [hderivq]
      simp
    rw [hdt, hd2]
    dsimp only [G]
    simpa only [add_sub_assoc] using
      weightedExpFloorEvolution_le (hpde (t := t) (x := x) ht) hdrift hchem hreaction
  have hqslab : wholeLineSlabSup T q ≤ 0 :=
    wholeLineSlabSup_le_of_scalar_pde hT hK hcontq hupperq hinitq
      hGcont hGstrict htimeq hspace1q hspace2q hpdeq
  intro t ht x
  have hqle : q t x ≤ wholeLineSlabSup T q :=
    le_wholeLineSlabSup hT.le hupperq ht x
  have hEnonneg : 0 ≤ E t := (hE0 t).le
  dsimp [q, B] at hqle ⊢
  have : E t * (wholeLineCauchyExpFloor C lam t - u t x) ≤ 0 :=
    hqle.trans hqslab
  have hmul :
      (wholeLineCauchyExpFloor C lam t - u t x) * E t ≤ 0 := by
    simpa [mul_comm] using this
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul (hE0 t))
