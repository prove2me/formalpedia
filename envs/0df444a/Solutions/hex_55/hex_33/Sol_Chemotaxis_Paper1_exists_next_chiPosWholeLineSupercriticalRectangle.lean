-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_next_chiPosWholeLineSupercriticalRectangle
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:23:34.142085+00:00
-- url     : https://prove2.me/submissions/669c9a49-69dd-446a-b9a5-ff61e9941b9b

import Definitions.hex_c2.hex_d5.Def_Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
import Definitions.hex_65.hex_8f.Def_Chemotaxis_Paper1_WholeLineChiPosTargetCeilingNatural
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Mathlib
import Theorems.hex_20.hex_bc.Thm_Chemotaxis_Paper1_exists_chiPos_supercritical_rectangle_round_targets
import Theorems.hex_4e.hex_ca.Thm_Chemotaxis_Paper1_wholeLine_ge_of_coupled_resolver_reaction_subsolution
import Theorems.hex_de.hex_bd.Thm_Chemotaxis_Paper1_wholeLine_le_of_weighted_resolver_reaction_supersolution

set_option maxSynthPendingDepth 3

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiZeroKPPFloor_hasDerivAt (C L lam t : ℝ) :
    HasDerivAt (chiZeroKPPFloor C L lam)
      (lam * (L - chiZeroKPPFloor C L lam t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hexp.const_mul (L - C)).const_sub L using 1 <;> (try rfl)
  simp [chiZeroKPPFloor]; ring
theorem chiZeroKPPFloor_le_target
    {C L lam t : ℝ} (hCL : C ≤ L) :
    chiZeroKPPFloor C L lam t ≤ L := by
  unfold chiZeroKPPFloor
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hCL) (Real.exp_nonneg _))
theorem chiZeroKPPFloor_ge_start
    {C L lam t : ℝ} (hCL : C ≤ L) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    C ≤ chiZeroKPPFloor C L lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiZeroKPPFloor
  have hgap : 0 ≤ L - C := sub_nonneg.mpr hCL
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiZeroKPPFloor_tendsto_target
    {C L lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstL : Tendsto (fun _t : ℝ => L) atTop (nhds L) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => L - C) atTop (nhds (L - C)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => L - (L - C) * Real.exp (-lam * t)) atTop (nhds L)
  simpa using hconstL.sub (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem chiPosTargetCeiling_zero (Ahat D lam : ℝ) :
    chiPosTargetCeiling Ahat D lam 0 = D := by
  simp [chiPosTargetCeiling]
theorem chiPosTargetCeiling_hasDerivAt (Ahat D lam t : ℝ) :
    HasDerivAt (chiPosTargetCeiling Ahat D lam)
      (-lam * (chiPosTargetCeiling Ahat D lam t - Ahat)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hasDerivAt_const t Ahat).add (hexp.const_mul (D - Ahat)) using 1 <;> (try rfl)
  simp [chiPosTargetCeiling]; ring
theorem chiPosTargetCeiling_ge_target
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D) :
    Ahat ≤ chiPosTargetCeiling Ahat D lam t := by
  unfold chiPosTargetCeiling
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hAD) (Real.exp_nonneg _))
theorem chiPosTargetCeiling_le_start
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    chiPosTargetCeiling Ahat D lam t ≤ D := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiPosTargetCeiling
  have hgap : 0 ≤ D - Ahat := sub_nonneg.mpr hAD
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiPosTargetCeiling_tendsto_target
    {Ahat D lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiPosTargetCeiling Ahat D lam) atTop (nhds Ahat) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstA : Tendsto (fun _t : ℝ => Ahat) atTop (nhds Ahat) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => D - Ahat) atTop (nhds (D - Ahat)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => Ahat + (D - Ahat) * Real.exp (-lam * t)) atTop (nhds Ahat)
  simpa using hconstA.add (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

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
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosFloorGap_continuous (p : CMParams) (M : ℝ) :
    Continuous (chiPosFloorGap p M) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosFloorGap
  exact (continuous_const.sub hα).sub
    (continuous_const.mul (hm.mul (continuous_const.sub hγ)))
theorem chiPosCeilingGap_continuous (p : CMParams) (ell : ℝ) :
    Continuous (chiPosCeilingGap p ell) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosCeilingGap
  exact (hα.sub continuous_const).sub
    (continuous_const.mul (hm.mul (hγ.sub continuous_const)))
theorem chiPosRectangleFloorRate_pos
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    0 < chiPosRectangleFloorRate p M C L := by
  unfold chiPosRectangleFloorRate
  exact div_pos (mul_pos hC hgap) (by linarith)
theorem chiPosRectangleFloorRate_mul_gap_le
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    chiPosRectangleFloorRate p M C L * (L - C) ≤
      C * chiPosFloorGap p M L := by
  have hden : 0 < L - C + 1 := by linarith
  have hfrac : (L - C) / (L - C + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosRectangleFloorRate
  calc
    (C * chiPosFloorGap p M L / (L - C + 1)) * (L - C) =
        (C * chiPosFloorGap p M L) * ((L - C) / (L - C + 1)) := by ring
    _ ≤ (C * chiPosFloorGap p M L) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hC hgap).le
    _ = C * chiPosFloorGap p M L := mul_one _
theorem chiPosRectangleCeilingRate_pos
    {p : CMParams} {ell A D : ℝ}
    (hA : 0 < A) (hAD : A < D) (hgap : 0 < chiPosCeilingGap p ell A) :
    0 < chiPosRectangleCeilingRate p ell A D := by
  unfold chiPosRectangleCeilingRate
  exact div_pos (mul_pos hA hgap) (by linarith)
theorem chiPosRectangleCeilingRate_mul_gap_le
    {p : CMParams} {ell A D : ℝ}
    (hA : 0 < A) (hAD : A < D) (hgap : 0 < chiPosCeilingGap p ell A) :
    chiPosRectangleCeilingRate p ell A D * (D - A) ≤
      A * chiPosCeilingGap p ell A := by
  have hden : 0 < D - A + 1 := by linarith
  have hfrac : (D - A) / (D - A + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosRectangleCeilingRate
  calc
    (A * chiPosCeilingGap p ell A / (D - A + 1)) * (D - A) =
        (A * chiPosCeilingGap p ell A) * ((D - A) / (D - A + 1)) := by ring
    _ ≤ (A * chiPosCeilingGap p ell A) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hA hgap).le
    _ = A * chiPosCeilingGap p ell A := mul_one _
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Algebraic fixed-point expansion of the paper wave operator at a positive
population value.  This is the exact nondivergence form consumed by the
buffered half-line comparison. -/
theorem paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos
    (p : CMParams) {c : ℝ} {q : ℝ → ℝ} {x : ℝ}
    (hqx : 0 < q x) :
    paperWaveOperator p c q q x =
      iteratedDeriv 2 q x + c * deriv q x -
        p.χ *
          (p.m * (q x) ^ (p.m - 1) * deriv q x *
              deriv (frozenElliptic p q) x +
            (q x) ^ p.m *
              (frozenElliptic p q x - (q x) ^ p.γ)) +
        reactionFun p.α (q x) := by
  have hpow_m : (q x) ^ p.m = q x * (q x) ^ (p.m - 1) := by
    calc
      (q x) ^ p.m = (q x) ^ (1 + (p.m - 1)) := by congr 1; ring
      _ = (q x) ^ (1 : ℝ) * (q x) ^ (p.m - 1) := by
        rw [Real.rpow_add hqx]
      _ = q x * (q x) ^ (p.m - 1) := by rw [Real.rpow_one]
  have hpow_tail :
      q x * (q x) ^ (p.m + p.γ - 1) =
        (q x) ^ p.m * (q x) ^ p.γ := by
    calc
      q x * (q x) ^ (p.m + p.γ - 1) =
          (q x) ^ (1 : ℝ) * (q x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
      _ = (q x) ^ ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hqx]
      _ = (q x) ^ (p.m + p.γ) := by congr 1; ring
      _ = (q x) ^ p.m * (q x) ^ p.γ := by
            rw [Real.rpow_add hqx]
  unfold paperWaveOperator reactionFun
  dsimp only
  linear_combination
    p.χ * frozenElliptic p q x * hpow_m + p.χ * hpow_tail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The time derivative of packaged restart data, stated using `deriv`. -/
theorem WholeLineChiPosCanonicalRestartData.time_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => d.q r x)
      (deriv (fun r : ℝ => d.q r x) s) s :=
  (d.time_operator hs).differentiableAt.hasDerivAt
/-- First spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => d.q s y)
      (deriv (fun y : ℝ => d.q s y) x) x :=
  ((d.slice_contDiff_two hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
/-- Second spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_deriv_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y)
      (deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x) x :=
  (d.slice_contDiff_two hs).differentiable_deriv_two.differentiableAt.hasDerivAt
/-- Expanded nondivergence-form PDE satisfied by packaged restart data. -/
theorem WholeLineChiPosCanonicalRestartData.expanded_pde
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    deriv (fun r : ℝ => d.q r x) s =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x +
        (0 : ℝ) * deriv (fun y : ℝ => d.q s y) x -
        p.χ *
          (p.m * (d.q s x) ^ (p.m - 1) *
              deriv (fun y : ℝ => d.q s y) x *
              deriv (frozenElliptic p (d.q s)) x +
            (d.q s x) ^ p.m *
              (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
        reactionFun p.α (d.q s x) := by
  have hiter : iteratedDeriv 2 (d.q s) x =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  calc
    deriv (fun r : ℝ => d.q r x) s =
        paperWaveOperator p 0 (d.q s) (d.q s) x := (d.time_operator hs).deriv
    _ = iteratedDeriv 2 (d.q s) x +
          (0 : ℝ) * deriv (d.q s) x -
          p.χ *
            (p.m * (d.q s x) ^ (p.m - 1) * deriv (d.q s) x *
                deriv (frozenElliptic p (d.q s)) x +
              (d.q s x) ^ p.m *
                (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
          reactionFun p.α (d.q s x) :=
      paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p (d.positive hs)
    _ = _ := by rw [hiter]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventual population ceiling gives the corresponding frozen resolver
ceiling on every positive restarted slice. -/
theorem WholeLineChiPosCanonicalRestartData.frozenElliptic_le_of_le
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G M : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hM : 0 ≤ M)
    (hqM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, d.q s x ≤ M)
    {s x : ℝ} (hs : 0 < s) :
    frozenElliptic p (d.q s) x ≤ M ^ p.γ := by
  apply frozenElliptic_le_of_rpow_le p
    (Real.rpow_nonneg hM p.γ)
    ((d.slice_contDiff_two hs).continuous)
    (fun y => (d.mem_Icc hs.le y).1)
  intro y
  exact Real.rpow_le_rpow (d.mem_Icc hs.le y).1 (hqM hs.le y)
    (zero_le_one.trans p.hγ)
/-- An eventual population floor gives the corresponding frozen resolver
floor on every positive restarted slice. -/
theorem WholeLineChiPosCanonicalRestartData.frozenElliptic_ge_of_ge
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G ell : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hG : 0 ≤ G) (hell : 0 ≤ ell)
    (hqell : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, ell ≤ d.q s x)
    {s x : ℝ} (hs : 0 < s) :
    ell ^ p.γ ≤ frozenElliptic p (d.q s) x := by
  apply frozenElliptic_ge_of_rpow_ge p
    (M := G ^ p.γ) (c := ell ^ p.γ)
    (Real.rpow_nonneg hG p.γ) (Real.rpow_nonneg hell p.γ)
    ((d.slice_contDiff_two hs).continuous)
    (fun y => (d.mem_Icc hs.le y).1)
  · intro y
    exact Real.rpow_le_rpow (d.mem_Icc hs.le y).1
      (d.mem_Icc hs.le y).2 (zero_le_one.trans p.hγ)
  · intro y
    exact Real.rpow_le_rpow hell (hqell hs.le y)
      (zero_le_one.trans p.hγ)
/-- Forward-time wrapper around the coupled whole-line floor comparison. -/
theorem WholeLineChiPosCanonicalRestartData.ge_of_coupled_subsolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dup : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {b : ℝ → ℝ}
    (hcontb : Continuous b)
    (hbrange : ∀ s, 0 ≤ s → b s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ d.q 0 x)
    (htimeb : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt b (deriv b s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      frozenElliptic p (d.q s) x ≤ Dup)
    (hpdeb : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv b s + p.χ * (b s) ^ p.m * (Dup - (b s) ^ p.γ) ≤
        reactionFun p.α (b s)) :
    ∀ s, 0 ≤ s → ∀ x, b s ≤ d.q s x := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_ge_of_coupled_resolver_reaction_subsolution
    p hchi hT hG d.continuous hcontb
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => hbrange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimeb ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdeb ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
/-- Forward-time wrapper around the coupled whole-line ceiling comparison. -/
theorem WholeLineChiPosCanonicalRestartData.le_of_weighted_supersolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dlo : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {a : ℝ → ℝ}
    (hconta : Continuous a)
    (harange : ∀ s, 0 ≤ s → a s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, d.q 0 x ≤ a 0)
    (htimea : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt a (deriv a s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      Dlo ≤ frozenElliptic p (d.q s) x)
    (hpdea : ∀ ⦃s : ℝ⦄, 0 < s →
      reactionFun p.α (a s) +
          p.χ * (a s) ^ p.m * ((a s) ^ p.γ - Dlo) ≤ deriv a s) :
    ∀ s, 0 ≤ s → ∀ x, d.q s x ≤ a s := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_le_of_weighted_resolver_reaction_supersolution
    p hchi hT hG d.continuous hconta
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => harange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimea ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdea ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosSupercriticalQ_pos (p : CMParams) :
    0 < chiPosSupercriticalQ p := by
  unfold chiPosSupercriticalQ
  linarith [p.hm, p.hγ]
theorem chiPosSupercriticalD_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < chiPosSupercriticalD p := by
  unfold chiPosSupercriticalD chiPosSupercriticalQ
  linarith
theorem chiPosSupercriticalFloorThreshold_pos
    {p : CMParams} (hχ : 0 < p.χ) :
    0 < chiPosSupercriticalFloorThreshold p := by
  unfold chiPosSupercriticalFloorThreshold
  have hq := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hχ hq) hα)
    (1 / chiPosSupercriticalD p)
theorem chiPosSupercriticalFloorThreshold_rpow_d
    {p : CMParams} (hχ : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p ^ chiPosSupercriticalD p =
      p.χ * chiPosSupercriticalQ p / p.α := by
  have hbase : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    exact div_nonneg (mul_nonneg hχ.le (chiPosSupercriticalQ_pos p).le)
      (zero_le_one.trans p.hα)
  have hd := chiPosSupercriticalD_pos hsuper
  unfold chiPosSupercriticalFloorThreshold
  rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
theorem chiPosSupercriticalFloorThreshold_lt_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p < 1 := by
  have hq : 0 < chiPosSupercriticalQ p := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hqα : chiPosSupercriticalQ p < p.α := by
    simpa [chiPosSupercriticalQ] using hsuper
  have hbase0 : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    positivity
  have hbaseχ : p.χ * chiPosSupercriticalQ p / p.α < p.χ := by
    rw [div_lt_iff₀ hα]
    nlinarith
  have hbase1 : p.χ * chiPosSupercriticalQ p / p.α < 1 :=
    hbaseχ.trans (by linarith)
  exact Real.rpow_lt_one hbase0 hbase1
    (one_div_pos.mpr (chiPosSupercriticalD_pos hsuper))
/-- General expansion of the floor residual into the three relevant powers. -/
theorem chiPosFloorGap_supercritical_expansion
    (p : CMParams) {M x : ℝ} (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) +
        p.χ * x ^ chiPosSupercriticalQ p := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ =
      x ^ chiPosSupercriticalQ p := by
    rw [← Real.rpow_add hx]
    congr 1
    unfold chiPosSupercriticalQ
    ring
  unfold chiPosFloorGap
  rw [mul_sub, hpow]
  ring
/-- General expansion of the ceiling residual into the three relevant powers. -/
theorem chiPosCeilingGap_supercritical_expansion
    (p : CMParams) {ell x : ℝ} (hx : 0 < x) :
    chiPosCeilingGap p ell x =
      x ^ p.α - 1 - p.χ * x ^ chiPosSupercriticalQ p +
        p.χ * ell ^ p.γ * x ^ (p.m - 1) := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ =
      x ^ chiPosSupercriticalQ p := by
    rw [← Real.rpow_add hx]
    congr 1
    unfold chiPosSupercriticalQ
    ring
  unfold chiPosCeilingGap
  rw [mul_sub, hpow]
  ring
/-- Below the monotonicity threshold the floor residual is strictly larger
than its reserve. -/
theorem chiPosSupercriticalFloorReserve_lt_gap
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M x : ℝ} (hM0 : 0 ≤ M) (hx : 0 < x)
    (hxθ : x ≤ chiPosSupercriticalFloorThreshold p) :
    chiPosSupercriticalFloorReserve p M < chiPosFloorGap p M x := by
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ1 : θ < 1 := by
    exact chiPosSupercriticalFloorThreshold_lt_one hχ hχhalf hsuper
  have hx1 : x < 1 := hxθ.trans_lt hθ1
  have hs0 : (0 : ℝ) ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hxs1 : x ^ (p.m - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hx.le hx1.le hs0
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hxdθ : x ^ d ≤ θ ^ d :=
    Real.rpow_le_rpow hx.le hxθ hd.le
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hqα : q < p.α := by
    simpa [q, chiPosSupercriticalQ] using hsuper
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hθdχ : θ ^ d < p.χ := by
    rw [hθd, div_lt_iff₀ hα]
    nlinarith
  have hxdχ : x ^ d < p.χ := hxdθ.trans_lt hθdχ
  have hq0 : 0 < q := by simpa [q] using chiPosSupercriticalQ_pos p
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hMγ : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 p.γ
  have hsplit : x ^ p.α = x ^ q * x ^ d := by
    rw [← Real.rpow_add hx]
    congr 1
    dsimp [q, d]
    unfold chiPosSupercriticalD
    ring
  rw [chiPosFloorGap_supercritical_expansion p hx]
  unfold chiPosSupercriticalFloorReserve
  change 1 - p.χ * M ^ p.γ <
    1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) + p.χ * x ^ q
  rw [hsplit]
  have hreserveTerm :
      0 ≤ p.χ * M ^ p.γ * (1 - x ^ (p.m - 1)) := by
    exact mul_nonneg
      (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
      (sub_nonneg.mpr hxs1)
  have hpowerTerm : 0 < x ^ q * (p.χ - x ^ d) := by
    exact mul_pos hxq (sub_pos.mpr hxdχ)
  nlinarith
/-- Derivative of the supercritical floor residual at a positive point. -/
theorem chiPosFloorGap_hasDerivAt_supercritical
    (p : CMParams) (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiPosFloorGap p M)
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
  have hα : HasDerivAt (fun y : ℝ => y ^ p.α)
      (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hm : HasDerivAt (fun y : ℝ => y ^ (p.m - 1))
      ((p.m - 1) * x ^ (p.m - 2)) x := by
    refine (Real.hasDerivAt_rpow_const
      (x := x) (p := p.m - 1) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hq : HasDerivAt (fun y : ℝ => y ^ chiPosSupercriticalQ p)
      (chiPosSupercriticalQ p *
        x ^ (chiPosSupercriticalQ p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let f : ℝ → ℝ := fun y =>
    1 - y ^ p.α - p.χ * M ^ p.γ * y ^ (p.m - 1) +
      p.χ * y ^ chiPosSupercriticalQ p
  have hf : HasDerivAt f
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
    dsimp [f]
    refine ((((hasDerivAt_const x (1 : ℝ)).sub hα).sub
      (hm.const_mul (p.χ * M ^ p.γ))).add (hq.const_mul p.χ)).congr_deriv ?_
    ring
  have heq : chiPosFloorGap p M =ᶠ[nhds x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact chiPosFloorGap_supercritical_expansion p hy
  exact hf.congr_of_eventuallyEq heq
/-- Derivative of the supercritical ceiling residual at a positive point. -/
theorem chiPosCeilingGap_hasDerivAt_supercritical
    (p : CMParams) (ell : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiPosCeilingGap p ell)
      (p.α * x ^ (p.α - 1) -
          p.χ * chiPosSupercriticalQ p *
            x ^ (chiPosSupercriticalQ p - 1) +
        p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)) x := by
  have hα : HasDerivAt (fun y : ℝ => y ^ p.α)
      (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hm : HasDerivAt (fun y : ℝ => y ^ (p.m - 1))
      ((p.m - 1) * x ^ (p.m - 2)) x := by
    refine (Real.hasDerivAt_rpow_const
      (x := x) (p := p.m - 1) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hq : HasDerivAt (fun y : ℝ => y ^ chiPosSupercriticalQ p)
      (chiPosSupercriticalQ p *
        x ^ (chiPosSupercriticalQ p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let f : ℝ → ℝ := fun y =>
    y ^ p.α - 1 - p.χ * y ^ chiPosSupercriticalQ p +
      p.χ * ell ^ p.γ * y ^ (p.m - 1)
  have hf : HasDerivAt f
      (p.α * x ^ (p.α - 1) -
          p.χ * chiPosSupercriticalQ p *
            x ^ (chiPosSupercriticalQ p - 1) +
        p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)) x := by
    dsimp [f]
    refine (((hα.sub_const 1).sub (hq.const_mul p.χ)).add
      (hm.const_mul (p.χ * ell ^ p.γ))).congr_deriv ?_
    ring
  have heq : chiPosCeilingGap p ell =ᶠ[nhds x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact chiPosCeilingGap_supercritical_expansion p hy
  exact hf.congr_of_eventuallyEq heq
/-- Above the explicit threshold the floor residual is strictly decreasing. -/
theorem chiPosFloorGap_strictAntiOn_threshold_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM0 : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M)
      (Set.Icc (chiPosSupercriticalFloorThreshold p) 1) := by
  have _ := hχhalf
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (chiPosFloorGap_continuous p M).continuousOn
  intro x hxint
  rw [interior_Icc] at hxint
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hχ
  have hx0 : 0 < x := hθ0.trans hxint.1
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hxd : θ ^ d < x ^ d :=
    Real.rpow_lt_rpow hθ0.le hxint.1 hd
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hcoef : p.χ * q < p.α * x ^ d := by
    rw [hθd] at hxd
    have := mul_lt_mul_of_pos_left hxd hα
    field_simp at this
    exact this
  have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 _
  have hlead :
      p.χ * q * x ^ (q - 1) < p.α * x ^ (p.α - 1) := by
    have hmul := mul_lt_mul_of_pos_right hcoef hxq
    have hsplit : x ^ (p.α - 1) = x ^ (q - 1) * x ^ d := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [q, d]
      unfold chiPosSupercriticalD
      ring
    rw [hsplit]
    nlinarith
  have htail :
      0 ≤ p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
        (sub_nonneg.mpr p.hm))
      (Real.rpow_nonneg hx0.le _)
  rw [(chiPosFloorGap_hasDerivAt_supercritical p M hx0).deriv]
  change -p.α * x ^ (p.α - 1) -
      p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
    p.χ * q * x ^ (q - 1) < 0
  linarith
/-- On and above one the supercritical ceiling residual is strictly
increasing. -/
theorem chiPosCeilingGap_strictMonoOn_Ici_one
    {p : CMParams} (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {ell : ℝ} (hell0 : 0 ≤ ell) :
    StrictMonoOn (chiPosCeilingGap p ell) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    (chiPosCeilingGap_continuous p ell).continuousOn
  intro x hxint
  rw [interior_Ici] at hxint
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  have hx0 : 0 < x := zero_lt_one.trans hxint
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hxd1 : 1 < x ^ d := Real.one_lt_rpow hxint hd
  have hq : 0 < q := by simpa [q] using chiPosSupercriticalQ_pos p
  have hqα : q < p.α := by simpa [q, chiPosSupercriticalQ] using hsuper
  have hχ1 : p.χ < 1 := by linarith
  have hcoef : p.χ * q < p.α * x ^ d := by
    have hχq : p.χ * q < q := by nlinarith
    have hαpos : 0 < p.α := zero_lt_one.trans_le p.hα
    nlinarith
  have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 _
  have hlead :
      p.χ * q * x ^ (q - 1) < p.α * x ^ (p.α - 1) := by
    have hmul := mul_lt_mul_of_pos_right hcoef hxq
    have hsplit : x ^ (p.α - 1) = x ^ (q - 1) * x ^ d := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [q, d]
      unfold chiPosSupercriticalD
      ring
    rw [hsplit]
    nlinarith
  have htail :
      0 ≤ p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hχ0 (Real.rpow_nonneg hell0 p.γ))
        (sub_nonneg.mpr p.hm))
      (Real.rpow_nonneg hx0.le _)
  rw [(chiPosCeilingGap_hasDerivAt_supercritical p ell hx0).deriv]
  change 0 < p.α * x ^ (p.α - 1) -
      p.χ * q * x ^ (q - 1) +
    p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)
  linarith
/-- A capped floor is a weighted subsolution whenever its endpoint residual
is bounded above by every residual traversed by the barrier. -/
theorem chiZeroKPPFloor_weighted_subsolution_of_gap_mono
    {p : CMParams} {M C L t : ℝ}
    (hC : 0 < C) (hCL : C < L)
    (hgap : 0 < chiPosFloorGap p M L)
    (hgapMono : ∀ B ∈ Set.Icc C L,
      chiPosFloorGap p M L ≤ chiPosFloorGap p M B)
    (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L)) t +
        p.χ * (chiZeroKPPFloor C L
          (chiPosRectangleFloorRate p M C L) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor C L
            (chiPosRectangleFloorRate p M C L) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L) t) := by
  let lam : ℝ := chiPosRectangleFloorRate p M C L
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam := chiPosRectangleFloorRate_pos hC hCL hgap
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hBpos : 0 < B := hC.trans_le hBge
  have hgapMonoB : chiPosFloorGap p M L ≤ chiPosFloorGap p M B :=
    hgapMono B ⟨hBge, hBle⟩
  have htime : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget : lam * (L - C) ≤ C * chiPosFloorGap p M L := by
    simpa [lam] using chiPosRectangleFloorRate_mul_gap_le hC hCL hgap
  have hprod : C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M B := by
    calc
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M L :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosFloorGap p M B :=
        mul_le_mul_of_nonneg_left hgapMonoB hBpos.le
  have hweighted : B * chiPosFloorGap p M B =
      reactionFun p.α B - p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by
    have hm : B * B ^ (p.m - 1) = B ^ p.m :=
      mul_rpow_sub_one p.m p.hm hBpos.le
    unfold chiPosFloorGap reactionFun
    calc
      B * (1 - B ^ p.α -
          p.χ * (B ^ (p.m - 1) * (M ^ p.γ - B ^ p.γ))) =
          B * (1 - B ^ p.α) -
            p.χ * (B * B ^ (p.m - 1)) * (M ^ p.γ - B ^ p.γ) := by ring
      _ = B * (1 - B ^ p.α) -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by rw [hm]
  change deriv (chiZeroKPPFloor C L lam) t +
      p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) ≤ reactionFun p.α B
  rw [hBderiv]
  linarith [htime, hbudget, hprod, hweighted]
/-- A capped ceiling is a weighted supersolution under the analogous
interval residual monotonicity condition. -/
theorem chiPosTargetCeiling_weighted_supersolution_of_gap_mono
    {p : CMParams} {ell A D t : ℝ}
    (hA : 0 < A) (hAD : A < D)
    (hgap : 0 < chiPosCeilingGap p ell A)
    (hgapMono : ∀ B ∈ Set.Icc A D,
      chiPosCeilingGap p ell A ≤ chiPosCeilingGap p ell B)
    (ht : 0 ≤ t) :
    reactionFun p.α
        (chiPosTargetCeiling A D
          (chiPosRectangleCeilingRate p ell A D) t) +
        p.χ * (chiPosTargetCeiling A D
          (chiPosRectangleCeilingRate p ell A D) t) ^ p.m *
          ((chiPosTargetCeiling A D
            (chiPosRectangleCeilingRate p ell A D) t) ^ p.γ - ell ^ p.γ) ≤
      deriv (chiPosTargetCeiling A D
        (chiPosRectangleCeilingRate p ell A D)) t := by
  let lam : ℝ := chiPosRectangleCeilingRate p ell A D
  let B : ℝ := chiPosTargetCeiling A D lam t
  have hlam : 0 < lam := chiPosRectangleCeilingRate_pos hA hAD hgap
  have hBderiv : deriv (chiPosTargetCeiling A D lam) t = -lam * (B - A) := by
    simpa [B] using (chiPosTargetCeiling_hasDerivAt A D lam t).deriv
  have hBge : A ≤ B := chiPosTargetCeiling_ge_target hAD.le
  have hBle : B ≤ D := chiPosTargetCeiling_le_start hAD.le hlam.le ht
  have hBpos : 0 < B := hA.trans_le hBge
  have hgapMonoB : chiPosCeilingGap p ell A ≤ chiPosCeilingGap p ell B :=
    hgapMono B ⟨hBge, hBle⟩
  have htime : lam * (B - A) ≤ lam * (D - A) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hBle A) hlam.le
  have hbudget : lam * (D - A) ≤ A * chiPosCeilingGap p ell A := by
    simpa [lam] using chiPosRectangleCeilingRate_mul_gap_le hA hAD hgap
  have hprod : A * chiPosCeilingGap p ell A ≤ B * chiPosCeilingGap p ell B := by
    calc
      A * chiPosCeilingGap p ell A ≤ B * chiPosCeilingGap p ell A :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosCeilingGap p ell B :=
        mul_le_mul_of_nonneg_left hgapMonoB hBpos.le
  have hweighted :
      reactionFun p.α B + p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) =
        -(B * chiPosCeilingGap p ell B) := by
    have hm : B * B ^ (p.m - 1) = B ^ p.m :=
      mul_rpow_sub_one p.m p.hm hBpos.le
    have hgapExpand : B * chiPosCeilingGap p ell B =
        B * (B ^ p.α - 1) -
          p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by
      unfold chiPosCeilingGap
      calc
        B * (B ^ p.α - 1 -
            p.χ * (B ^ (p.m - 1) * (B ^ p.γ - ell ^ p.γ))) =
            B * (B ^ p.α - 1) -
              p.χ * (B * B ^ (p.m - 1)) *
                (B ^ p.γ - ell ^ p.γ) := by ring
        _ = B * (B ^ p.α - 1) -
            p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by rw [hm]
    rw [hgapExpand]
    unfold reactionFun
    ring
  change reactionFun p.α B + p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) ≤
      deriv (chiPosTargetCeiling A D lam) t
  rw [hBderiv, hweighted]
  linarith [htime, hbudget, hprod]
/-- The raw floor target is below every residual traversed from the old floor. -/
theorem ChiPosSupercriticalRectangleRoundTargets.floor_gap_le_on
    {p : CMParams} {ell M δ C : ℝ}
    (r : ChiPosSupercriticalRectangleRoundTargets p ell M δ)
    (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hC : 0 < C) (hM0 : 0 ≤ M) :
    ∀ B ∈ Set.Icc C r.Lraw,
      chiPosFloorGap p M r.Lraw ≤ chiPosFloorGap p M B := by
  intro B hB
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  by_cases hBθ : B ≤ θ
  · exact (r.floor_raw_margin_lt_reserve.trans
      (chiPosSupercriticalFloorReserve_lt_gap hχ hχhalf hsuper hM0
        (hC.trans_le hB.1) hBθ)).le
  · have hθB : θ < B := lt_of_not_ge hBθ
    by_cases hEq : B = r.Lraw
    · simp [hEq]
    · have hBL : B < r.Lraw := lt_of_le_of_ne hB.2 hEq
      exact (chiPosFloorGap_strictAntiOn_threshold_one hχ hχhalf hsuper hM0
        ⟨hθB.le, hB.2.trans r.Lraw_le_one⟩
        ⟨r.threshold_lt_L.le.trans r.L_lt_Lraw.le, r.Lraw_le_one⟩
        hBL).le
/-- The raw ceiling target is below every residual traversed from it to the
old ceiling. -/
theorem ChiPosSupercriticalRectangleRoundTargets.ceiling_gap_le_on
    {p : CMParams} {ell M δ : ℝ}
    (r : ChiPosSupercriticalRectangleRoundTargets p ell M δ)
    (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α) (hell : 0 < ell) :
    ∀ B ∈ Set.Icc r.Araw M,
      chiPosCeilingGap p r.L r.Araw ≤ chiPosCeilingGap p r.L B := by
  intro B hB
  exact (chiPosCeilingGap_strictMonoOn_Ici_one hχ0 hχhalf hsuper
    (hell.trans r.ell_lt_L).le).monotoneOn
      r.one_le_Araw (r.one_le_Araw.trans hB.1) hB.1
theorem ChiPosSupercriticalRectangleRoundTargets.floor_weighted_subsolution
    {p : CMParams} {ell M δ t : ℝ}
    (r : ChiPosSupercriticalRectangleRoundTargets p ell M δ)
    (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hell : 0 < ell) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor ell r.Lraw
      (chiPosRectangleFloorRate p M ell r.Lraw)) t +
        p.χ * (chiZeroKPPFloor ell r.Lraw
          (chiPosRectangleFloorRate p M ell r.Lraw) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor ell r.Lraw
            (chiPosRectangleFloorRate p M ell r.Lraw) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor ell r.Lraw
          (chiPosRectangleFloorRate p M ell r.Lraw) t) := by
  exact chiZeroKPPFloor_weighted_subsolution_of_gap_mono hell
    (r.ell_lt_L.trans r.L_lt_Lraw) r.floor_raw_margin
    (r.floor_gap_le_on hχ hχhalf hsuper hell hM0) ht
theorem ChiPosSupercriticalRectangleRoundTargets.ceiling_weighted_supersolution
    {p : CMParams} {ell M δ t : ℝ}
    (r : ChiPosSupercriticalRectangleRoundTargets p ell M δ)
    (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hell : 0 < ell) (ht : 0 ≤ t) :
    reactionFun p.α
        (chiPosTargetCeiling r.Araw M
          (chiPosRectangleCeilingRate p r.L r.Araw M) t) +
        p.χ * (chiPosTargetCeiling r.Araw M
          (chiPosRectangleCeilingRate p r.L r.Araw M) t) ^ p.m *
          ((chiPosTargetCeiling r.Araw M
            (chiPosRectangleCeilingRate p r.L r.Araw M) t) ^ p.γ -
              r.L ^ p.γ) ≤
      deriv (chiPosTargetCeiling r.Araw M
        (chiPosRectangleCeilingRate p r.L r.Araw M)) t := by
  exact chiPosTargetCeiling_weighted_supersolution_of_gap_mono
    (zero_lt_one.trans_le r.one_le_Araw)
    (r.Araw_lt_A.trans r.A_lt_M) r.ceiling_raw_margin
    (r.ceiling_gap_le_on hχ.le hχhalf hsuper hell) ht
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {G δ : ℝ} (hG : 0 ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hδ : 0 < δ)
    (old : ChiPosWholeLineSupercriticalRectangle p (wholeLineCauchyGlobalU p u₀)) :
    Nonempty {new : ChiPosWholeLineSupercriticalRectangle p
        (wholeLineCauchyGlobalU p u₀) //
      ChiPosWholeLineRectangleStep p δ
        old.toChiPosWholeLineRectangle new.toChiPosWholeLineRectangle} := by
  obtain ⟨targets⟩ := exists_chiPos_supercritical_rectangle_round_targets
    hchi hchi_half hsuper old.ell_pos old.ell_lt_one old.one_lt_M
      old.M_rpow_alpha_lt_two old.floor_margin old.ceiling_margin hδ
  let H : ℝ := max G old.M
  have hH : 0 ≤ H := hG.trans (le_max_left G old.M)
  have hMH : old.M ≤ H := le_max_right G old.M
  have hglobalH : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ H := by
    intro t ht x
    exact (hglobal ht x).trans (le_max_left G old.M)
  let t₀ : ℝ := max old.start 1
  have ht₀ : 0 < t₀ :=
    zero_lt_one.trans_le (le_max_right old.start 1)
  have hold_t₀ : old.start ≤ t₀ := le_max_left old.start 1
  let floorData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₀ hglobalH
  have hfloorDataM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      floorData.q s x ≤ old.M := by
    intro s hs x
    rw [floorData.eq_global hs x]
    exact (old.bounds (t₀ + s) (by
      exact hold_t₀.trans (le_add_of_nonneg_right hs)) x).2
  let floorRate : ℝ :=
    chiPosRectangleFloorRate p old.M old.ell targets.Lraw
  let floorBarrier : ℝ → ℝ :=
    chiZeroKPPFloor old.ell targets.Lraw floorRate
  have hfloorRate : 0 < floorRate := by
    exact chiPosRectangleFloorRate_pos old.ell_pos
      (targets.ell_lt_L.trans targets.L_lt_Lraw)
      targets.floor_raw_margin
  have hfloorInit : ∀ x, floorBarrier 0 ≤ floorData.q 0 x := by
    intro x
    rw [show floorBarrier 0 = old.ell by simp [floorBarrier]]
    rw [floorData.eq_global (s := 0) le_rfl x]
    simpa using (old.bounds t₀ hold_t₀ x).1
  have hfloorRange : ∀ s, 0 ≤ s →
      floorBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : old.ell ≤ floorBarrier s := by
      exact chiZeroKPPFloor_ge_start
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le hfloorRate.le hs
    have hle : floorBarrier s ≤ targets.Lraw := by
      exact chiZeroKPPFloor_le_target
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le
    exact ⟨old.ell_pos.le.trans hge,
      hle.trans (targets.Lraw_le_one.trans
        (old.one_lt_M.le.trans hMH))⟩
  have hfloorAll : ∀ s, 0 ≤ s → ∀ x,
      floorBarrier s ≤ floorData.q s x := by
    apply floorData.ge_of_coupled_subsolution hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).continuousAt
    · exact hfloorRange
    · exact hfloorInit
    · intro s hs
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact floorData.frozenElliptic_le_of_le
        (M := old.M) (s := s) (x := x)
        (zero_le_one.trans old.one_lt_M.le) hfloorDataM hs
    · intro s hs
      exact targets.floor_weighted_subsolution hchi hchi_half hsuper
        old.ell_pos (zero_le_one.trans old.one_lt_M.le) hs.le
  have hfloorTend : Tendsto floorBarrier atTop (nhds targets.Lraw) := by
    exact chiZeroKPPFloor_tendsto_target hfloorRate
  have hfloorNhd : Set.Ioi targets.L ∈ nhds targets.Lraw :=
    Ioi_mem_nhds targets.L_lt_Lraw
  obtain ⟨Sfloor, hSfloor⟩ := eventually_atTop.1
    (hfloorTend.eventually hfloorNhd)
  let sfloor : ℝ := max Sfloor 0
  have hsfloor : 0 ≤ sfloor := le_max_right Sfloor 0
  have hS_sfloor : Sfloor ≤ sfloor := le_max_left Sfloor 0
  let t₁ : ℝ := t₀ + sfloor
  have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
  let ceilingData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₁ hglobalH
  have hceilingDataM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      ceilingData.q s x ≤ old.M := by
    intro s hs x
    rw [ceilingData.eq_global hs x]
    exact (old.bounds (t₁ + s) (by
      have : old.start ≤ t₁ := by
        dsimp [t₁]
        exact hold_t₀.trans (le_add_of_nonneg_right hsfloor)
      exact this.trans (le_add_of_nonneg_right hs)) x).2
  have hceilingDataL : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      targets.L ≤ ceilingData.q s x := by
    intro s hs x
    have helapsed : 0 ≤ sfloor + s := add_nonneg hsfloor hs
    have hbarrier : targets.L ≤ floorBarrier (sfloor + s) := by
      exact (hSfloor (sfloor + s) (hS_sfloor.trans
        (le_add_of_nonneg_right hs))).le
    have hcomp := hfloorAll (sfloor + s) helapsed x
    calc
      targets.L ≤ floorBarrier (sfloor + s) := hbarrier
      _ ≤ floorData.q (sfloor + s) x := hcomp
      _ = ceilingData.q s x := by
        rw [floorData.eq_global helapsed x, ceilingData.eq_global hs x]
        apply congrArg (fun time : ℝ =>
          wholeLineCauchyGlobalU p u₀ time x)
        dsimp [t₁]
        ring
  let ceilingRate : ℝ :=
    chiPosRectangleCeilingRate p targets.L targets.Araw old.M
  let ceilingBarrier : ℝ → ℝ :=
    chiPosTargetCeiling targets.Araw old.M ceilingRate
  have hceilingRate : 0 < ceilingRate := by
    exact chiPosRectangleCeilingRate_pos
      (zero_lt_one.trans_le targets.one_le_Araw)
      (targets.Araw_lt_A.trans targets.A_lt_M)
      targets.ceiling_raw_margin
  have hceilingInit : ∀ x, ceilingData.q 0 x ≤ ceilingBarrier 0 := by
    intro x
    rw [show ceilingBarrier 0 = old.M by simp [ceilingBarrier]]
    exact hceilingDataM le_rfl x
  have hceilingRange : ∀ s, 0 ≤ s →
      ceilingBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : targets.Araw ≤ ceilingBarrier s :=
      chiPosTargetCeiling_ge_target
        (targets.Araw_lt_A.trans targets.A_lt_M).le
    have hle : ceilingBarrier s ≤ old.M :=
      chiPosTargetCeiling_le_start
        (targets.Araw_lt_A.trans targets.A_lt_M).le hceilingRate.le hs
    exact ⟨(zero_le_one.trans targets.one_le_Araw).trans hge,
      hle.trans hMH⟩
  have hceilingAll : ∀ s, 0 ≤ s → ∀ x,
      ceilingData.q s x ≤ ceilingBarrier s := by
    apply ceilingData.le_of_weighted_supersolution
      (Dlo := targets.L ^ p.γ) (a := ceilingBarrier) hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).continuousAt
    · exact hceilingRange
    · exact hceilingInit
    · intro s hs
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact ceilingData.frozenElliptic_ge_of_ge
        (ell := targets.L) (s := s) (x := x) hH
        (old.ell_pos.trans targets.ell_lt_L).le hceilingDataL hs
    · intro s hs
      exact targets.ceiling_weighted_supersolution hchi hchi_half
        hsuper old.ell_pos hs.le
  have hceilingTend : Tendsto ceilingBarrier atTop (nhds targets.Araw) := by
    exact chiPosTargetCeiling_tendsto_target hceilingRate
  have hceilingNhd : Set.Iio targets.A ∈ nhds targets.Araw :=
    Iio_mem_nhds targets.Araw_lt_A
  obtain ⟨Sceiling, hSceiling⟩ := eventually_atTop.1
    (hceilingTend.eventually hceilingNhd)
  let sceiling : ℝ := max Sceiling 0
  have hsceiling : 0 ≤ sceiling := le_max_right Sceiling 0
  have hS_sceiling : Sceiling ≤ sceiling := le_max_left Sceiling 0
  have hnewMα : targets.A ^ p.α < 2 := by
    have hA0 : 0 ≤ targets.A :=
      zero_le_one.trans (targets.one_le_Araw.trans targets.Araw_lt_A.le)
    exact (Real.rpow_lt_rpow hA0 targets.A_lt_M
      (zero_lt_one.trans_le p.hα)).trans old.M_rpow_alpha_lt_two
  let new : ChiPosWholeLineSupercriticalRectangle p
      (wholeLineCauchyGlobalU p u₀) :=
    { ell := targets.L
      M := targets.A
      start := t₁ + sceiling
      ell_pos := old.ell_pos.trans targets.ell_lt_L
      ell_lt_one := targets.L_lt_Lraw.trans_le targets.Lraw_le_one
      one_lt_M := targets.one_le_Araw.trans_lt targets.Araw_lt_A
      floor_margin := targets.next_floor_margin
      ceiling_margin := targets.next_ceiling_margin
      M_rpow_alpha_lt_two := hnewMα
      bounds := by
        intro t ht x
        let s : ℝ := t - t₁
        have hs : 0 ≤ s := by
          dsimp [s]
          linarith
        have hsc : sceiling ≤ s := by
          dsimp [s]
          linarith
        have hlower := hceilingDataL hs x
        have hupperComp := hceilingAll s hs x
        have hupperBarrier : ceilingBarrier s ≤ targets.A :=
          (hSceiling s (hS_sceiling.trans hsc)).le
        have heq : t₁ + s = t := by dsimp [s]; ring
        rw [ceilingData.eq_global hs x, heq] at hlower hupperComp
        exact ⟨hlower, hupperComp.trans hupperBarrier⟩ }
  refine ⟨⟨new, ?_⟩⟩
  exact
    { ell_le := targets.ell_lt_L.le
      M_le := targets.A_lt_M.le
      floor_budget := targets.floor_delta
      ceiling_budget := targets.ceiling_delta }
