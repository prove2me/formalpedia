-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineSlab_le_expCeiling_of_nonpositive_resolver_pde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:32:50.07889+00:00
-- url     : https://prove2.me/submissions/0390cc1a-d4b0-4ca2-9d9e-29ad84cdd45e

import Definitions.hex_1c.hex_7c.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeBound
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyExpCeiling_zero (C : ℝ) :
    wholeLineCauchyExpCeiling C 0 = C := by
  simp [wholeLineCauchyExpCeiling]
theorem wholeLineCauchyExpCeiling_hasDerivAt (C t : ℝ) :
    HasDerivAt (wholeLineCauchyExpCeiling C)
      (-((C - 1) * Real.exp (-t))) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s))
      (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  refine ((hasDerivAt_const t (1 : ℝ)).add
    (hexp.const_mul (C - 1))).congr_deriv ?_
  ring
theorem wholeLineCauchyExpCeiling_one_le
    {C t : ℝ} (hC : 1 ≤ C) :
    1 ≤ wholeLineCauchyExpCeiling C t := by
  unfold wholeLineCauchyExpCeiling
  have hmul : 0 ≤ (C - 1) * Real.exp (-t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpCeiling_le
    {C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) :
    wholeLineCauchyExpCeiling C t ≤ C := by
  have hexp : Real.exp (-t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  unfold wholeLineCauchyExpCeiling
  nlinarith [sub_nonneg.mpr hC, Real.exp_pos (-t)]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) (hχ : p.χ ≤ 0)
    {T C A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : 1 ≤ C)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ u t x)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, u 0 x ≤ C)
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
      u t x ≤ wholeLineCauchyExpCeiling C t := by
  let B : ℝ → ℝ := wholeLineCauchyExpCeiling C
  let w : ℝ → ℝ → ℝ := fun t x => u t x - B t
  have hA0 : 0 ≤ A := by
    linarith [hnonneg 0 ⟨le_rfl, hT.le⟩ 0,
      hupper 0 ⟨le_rfl, hT.le⟩ 0]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hB1 : ∀ t, 1 ≤ B t := by
    intro t
    exact wholeLineCauchyExpCeiling_one_le hC
  have hBC : ∀ t ∈ Set.Icc (0 : ℝ) T, B t ≤ C := by
    intro t ht
    exact wholeLineCauchyExpCeiling_le hC ht.1
  have hcontw : Continuous (fun q : ℝ × ℝ => w q.1 q.2) := by
    have hBcont : Continuous B := by
      exact continuous_const.add
                (continuous_const.mul (Real.continuous_exp.comp continuous_id.neg))
    exact hcont.sub (hBcont.comp continuous_fst)
  have hupperw : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, w t x ≤ A := by
    intro t ht x
    dsimp [w]
    linarith [hupper t ht x, hB1 t]
  have hinitw : ∀ x, w 0 x ≤ 0 := by
    intro x
    simpa [w, B, wholeLineCauchyExpCeiling_zero] using hinit x
  have hBderiv : ∀ t, HasDerivAt B (-(B t - 1)) t := by
    intro t
    refine (wholeLineCauchyExpCeiling_hasDerivAt C t).congr_deriv ?_
    simp [B, wholeLineCauchyExpCeiling]
  have hdtw : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => w s x)
        (deriv (fun s : ℝ => u s x) t + (B t - 1)) t := by
    intro t x ht
    dsimp [w]
    refine ((htime ht).sub (hBderiv t)).congr_deriv ?_
    ring
  have htimew : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => w s x)
        (deriv (fun s : ℝ => w s x) t) t := by
    intro t x ht
    exact (hdtw ht).differentiableAt.hasDerivAt
  have hspace1w : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => w t y)
        (deriv (fun y : ℝ => w t y) x) x := by
    intro t x ht
    have hd := (hspace1 (t := t) (x := x) ht).sub_const (B t)
    simpa [w] using hd.differentiableAt.hasDerivAt
  have hderivw : ∀ t,
      (fun y : ℝ => deriv (fun z : ℝ => w t z) y) =
        fun y : ℝ => deriv (fun z : ℝ => u t z) y := by
    intro t
    funext y
    simp [w, deriv_sub_const]
  have hspace2w : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => w t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x) x := by
    intro t x ht
    rw [hderivw]
    exact hspace2 ht
  let L : ℝ := wholeLineSlabSup T w
  let R : ℝ := C + A
  let K : ℝ := |p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ
  let Kchem : ℝ := (-p.χ) * A ^ p.m * rpowLip p.γ R
  let Kreact : ℝ := reactionLip p.α R
  let G : ℝ → ℝ := fun r =>
    Kchem * (L - r) + Kreact * max (-r) 0 - max r 0
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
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
      (rpowLip_nonneg p.hγ hR0)
  have hKreact : 0 ≤ Kreact := by
    exact reactionLip_nonneg p.hα hR0
  have hGcont : Continuous G := by
    dsimp [G]
    fun_prop
  have hGstrict : 0 < wholeLineSlabSup T w →
      G (wholeLineSlabSup T w) < 0 := by
    intro hL
    have hL0 : 0 ≤ L := hL.le
    have hnegL : -L ≤ 0 := neg_nonpos.mpr hL0
    dsimp [G]
    rw [max_eq_right hnegL, max_eq_left hL0]
    simp [L]
    simpa [L] using (neg_neg_iff_pos.mpr hL)
  have hLA : L ≤ A := wholeLineSlabSup_le hT.le hupperw
  have hpdew : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => w s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x +
          K * |deriv (fun y : ℝ => w t y) x| + G (w t x) := by
    intro t x ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hu0 : 0 ≤ u t x := hnonneg t htIcc x
    have huA : u t x ≤ A := hupper t htIcc x
    have hBt1 : 1 ≤ B t := hB1 t
    have hBtC : B t ≤ C := hBC t htIcc
    have hwL : w t x ≤ L :=
      le_wholeLineSlabSup hT.le hupperw htIcc x
    have hLw0 : 0 ≤ L - w t x := sub_nonneg.mpr hwL
    have hsliceCont : Continuous (u t) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hsliceC : IsCUnifBdd (u t) := by
      refine ⟨hsliceCont, ⟨A, ?_⟩⟩
      intro y
      rw [abs_of_nonneg (hnonneg t htIcc y)]
      exact hupper t htIcc y
    have hBL0 : 0 ≤ B t + L := by
      have := add_le_add_left hwL (B t)
      dsimp [w] at this
      linarith
    have huBL : ∀ y, u t y ≤ B t + L := by
      intro y
      have hwy := le_wholeLineSlabSup hT.le hupperw htIcc y
      dsimp [w] at hwy
      linarith
    have hvBL : frozenElliptic p (u t) x ≤ (B t + L) ^ p.γ := by
      apply frozenElliptic_le_of_rpow_le p
        (Real.rpow_nonneg hBL0 p.γ) hsliceCont (hnonneg t htIcc)
      intro y
      exact Real.rpow_le_rpow (hnonneg t htIcc y) (huBL y)
        (zero_le_one.trans p.hγ)
    have hvA : frozenElliptic p (u t) x ≤ A ^ p.γ := by
      apply frozenElliptic_le_of_rpow_le p
        (Real.rpow_nonneg hA0 p.γ) hsliceCont (hnonneg t htIcc)
      intro y
      exact Real.rpow_le_rpow (hnonneg t htIcc y) (hupper t htIcc y)
        (zero_le_one.trans p.hγ)
    have hvxA : |deriv (frozenElliptic p (u t)) x| ≤ A ^ p.γ :=
      (frozenElliptic_deriv_abs_le p hsliceC (hnonneg t htIcc) x).trans hvA
    have humA : (u t x) ^ (p.m - 1) ≤ A ^ (p.m - 1) :=
      Real.rpow_le_rpow hu0 huA (sub_nonneg.mpr p.hm)
    have hdrift :
        -p.χ * (p.m * (u t x) ^ (p.m - 1) *
            deriv (fun y : ℝ => u t y) x *
            deriv (frozenElliptic p (u t)) x) ≤
          K * |deriv (fun y : ℝ => u t y) x| := by
      calc
        -p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x)
            ≤ |-p.χ * (p.m * (u t x) ^ (p.m - 1) *
              deriv (fun y : ℝ => u t y) x *
              deriv (frozenElliptic p (u t)) x)| := le_abs_self _
        _ = |p.χ| * p.m * (u t x) ^ (p.m - 1) *
              |deriv (fun y : ℝ => u t y) x| *
              |deriv (frozenElliptic p (u t)) x| := by
              rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (zero_le_one.trans p.hm),
                abs_of_nonneg (Real.rpow_nonneg hu0 _)]
              ring
        _ ≤ K * |deriv (fun y : ℝ => u t y) x| := by
              have hcoef0 : 0 ≤ |p.χ| * p.m :=
                mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm)
              have hux0 : 0 ≤ |deriv (fun y : ℝ => u t y) x| := abs_nonneg _
              have huv :
                  (u t x) ^ (p.m - 1) *
                      |deriv (frozenElliptic p (u t)) x| ≤
                    A ^ (p.m - 1) * A ^ p.γ :=
                mul_le_mul humA hvxA (abs_nonneg _)
                  (Real.rpow_nonneg hA0 _)
              dsimp [K]
              calc
                |p.χ| * p.m * (u t x) ^ (p.m - 1) *
                      |deriv (fun y : ℝ => u t y) x| *
                      |deriv (frozenElliptic p (u t)) x|
                    = (|p.χ| * p.m) *
                        |deriv (fun y : ℝ => u t y) x| *
                        ((u t x) ^ (p.m - 1) *
                          |deriv (frozenElliptic p (u t)) x|) := by ring
                _ ≤ (|p.χ| * p.m) *
                        |deriv (fun y : ℝ => u t y) x| *
                        (A ^ (p.m - 1) * A ^ p.γ) :=
                  mul_le_mul_of_nonneg_left huv (mul_nonneg hcoef0 hux0)
                _ = |p.χ| * p.m * A ^ (p.m - 1) * A ^ p.γ *
                      |deriv (fun y : ℝ => u t y) x| := by ring
    have hBLR : B t + L ≤ R := by
      dsimp [R]
      linarith
    have huR : u t x ≤ R := huA.trans (by dsimp [R]; linarith)
    have hpowLip := (rpow_m_lipschitz_on_Icc
      (m := p.γ) (M := R) p.hγ hR0).dist_le_mul
        (B t + L) ⟨hBL0, hBLR⟩ (u t x) ⟨hu0, huR⟩
    have hpowdiff :
        (B t + L) ^ p.γ - (u t x) ^ p.γ ≤
          rpowLip p.γ R * (L - w t x) := by
      have hpoword : (u t x) ^ p.γ ≤ (B t + L) ^ p.γ :=
        Real.rpow_le_rpow hu0 (huBL x) (zero_le_one.trans p.hγ)
      rw [Real.coe_toNNReal _ (rpowLip_nonneg p.hγ hR0)] at hpowLip
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpoword),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (huBL x))] at hpowLip
      dsimp [w] at hpowLip ⊢
      convert hpowLip using 1; ring
    have humpA : (u t x) ^ p.m ≤ A ^ p.m :=
      Real.rpow_le_rpow hu0 huA (zero_le_one.trans p.hm)
    have hchem :
        -p.χ * ((u t x) ^ p.m *
            (frozenElliptic p (u t) x - (u t x) ^ p.γ)) ≤
          Kchem * (L - w t x) := by
      have hcoef0 : 0 ≤ (-p.χ) * (u t x) ^ p.m :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hu0 _)
      have hLip0 : 0 ≤ rpowLip p.γ R := rpowLip_nonneg p.hγ hR0
      calc
        -p.χ * ((u t x) ^ p.m *
              (frozenElliptic p (u t) x - (u t x) ^ p.γ))
            = ((-p.χ) * (u t x) ^ p.m) *
                (frozenElliptic p (u t) x - (u t x) ^ p.γ) := by ring
        _ ≤ ((-p.χ) * (u t x) ^ p.m) *
                ((B t + L) ^ p.γ - (u t x) ^ p.γ) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hvBL _) hcoef0
        _ ≤ ((-p.χ) * (u t x) ^ p.m) *
                (rpowLip p.γ R * (L - w t x)) :=
          mul_le_mul_of_nonneg_left hpowdiff hcoef0
        _ ≤ ((-p.χ) * A ^ p.m) *
                (rpowLip p.γ R * (L - w t x)) := by
          have hright0 : 0 ≤ rpowLip p.γ R * (L - w t x) :=
            mul_nonneg hLip0 hLw0
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left humpA (by linarith)) hright0
        _ = Kchem * (L - w t x) := by
          dsimp [Kchem]
          ring
    have hBpow : B t ≤ (B t) ^ p.α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hBt1 p.hα
    have hBsuper : reactionFun p.α (B t) ≤ -(B t - 1) := by
      dsimp [reactionFun]
      nlinarith
    have hreaction :
        reactionFun p.α (u t x) + (B t - 1) ≤
          Kreact * max (-(w t x)) 0 - max (w t x) 0 := by
      by_cases hw0 : 0 ≤ w t x
      · have hu1 : 1 ≤ u t x := by
          dsimp [w] at hw0
          linarith
        have hupow : u t x ≤ (u t x) ^ p.α := by
          simpa using Real.rpow_le_rpow_of_exponent_le hu1 p.hα
        rw [max_eq_right (neg_nonpos.mpr hw0), max_eq_left hw0]
        dsimp [reactionFun, w] at hupow ⊢
        nlinarith
      · have hwneg : w t x < 0 := lt_of_not_ge hw0
        have hBtR : B t ≤ R := hBtC.trans (by dsimp [R]; linarith)
        have hLip := (reaction_lipschitz_on_Icc
          (a := p.α) (M := R) p.hα hR0).dist_le_mul
            (u t x) ⟨hu0, huR⟩ (B t) ⟨by linarith, hBtR⟩
        rw [Real.coe_toNNReal _ (reactionLip_nonneg p.hα hR0)] at hLip
        have habs : |reactionFun p.α (u t x) - reactionFun p.α (B t)| ≤
            Kreact * |u t x - B t| := by
          simpa [Real.dist_eq, Kreact] using hLip
        rw [max_eq_left (neg_nonneg.mpr hwneg.le),
          max_eq_right hwneg.le]
        have hdiff :
            reactionFun p.α (u t x) - reactionFun p.α (B t) ≤
              Kreact * (-(w t x)) := by
          have hle := (le_abs_self
            (reactionFun p.α (u t x) - reactionFun p.α (B t))).trans habs
          rw [abs_of_nonpos] at hle
          · simpa [w] using hle
          · simpa [w] using hwneg.le
        linarith
    have hdt : deriv (fun s : ℝ => w s x) t =
        deriv (fun s : ℝ => u s x) t + (B t - 1) := (hdtw ht).deriv
    have hd1 : deriv (fun y : ℝ => w t y) x =
        deriv (fun y : ℝ => u t y) x := by
      simp [w, deriv_sub_const]
    have hd2 : deriv (fun y : ℝ => deriv (fun z : ℝ => w t z) y) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x := by
      rw [hderivw]
    rw [hdt, hpde ht, hd1, hd2]
    dsimp [G]
    linarith
  have hwslab : wholeLineSlabSup T w ≤ 0 :=
    wholeLineSlabSup_le_of_scalar_pde hT hK hcontw hupperw hinitw
      hGcont hGstrict htimew hspace1w hspace2w hpdew
  intro t ht x
  have hwle : w t x ≤ wholeLineSlabSup T w :=
    le_wholeLineSlabSup hT.le hupperw ht x
  dsimp [w, B] at hwle ⊢
  linarith
