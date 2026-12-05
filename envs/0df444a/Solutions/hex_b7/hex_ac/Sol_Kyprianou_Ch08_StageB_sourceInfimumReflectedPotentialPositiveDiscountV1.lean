-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumReflectedPotentialPositiveDiscountV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:26:14.550105+00:00
-- url     : https://prove2.me/submissions/66ebf879-2e2a-44e4-9a86-f3c37d850801
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_6e.hex_df.Thm_Kyprianou_Ch08_StageB_part_result8_10_ii_v2
import Theorems.hex_49.hex_fd.Thm_Kyprianou_Ch08_StageB_sourceInfimumUnrestrictedOccupationPositiveV1
import Theorems.hex_d3.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceInfimumOccupationUpperStopSplitV1
import Theorems.hex_a3.hex_68.Thm_Kyprianou_Ch08_StageB_withDensityCancelAddedNonnegativeRealDensityV1
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem reflectedZ_nonneg (ψ : ℝ → ℝ) (W : ℝ → ℝ) (q z : ℝ)
    (hW : IsQScale ψ q W) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    0 ≤ Zscale q W z := by
  unfold Zscale
  exact add_nonneg zero_le_one (mul_nonneg hq
    (intervalIntegral.integral_nonneg_of_forall hz hW.2.2.1))

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a) :
    IsInfimumReflectedPotential P D.X q x a
      ((volume.restrict (Set.Ico 0 a)).withDensity
      (fun y : ℝ => ENNReal.ofReal
        (W q (a-y) * Zscale q (W q) x / Zscale q (W q) a - W q (x-y))))
 := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let T (y : ℝ) := Phi ψ q / q * Real.exp (-(Phi ψ q) * y)
  let F (z y : ℝ) := Zscale q (W q) z * T y - W q (z-y)
  let V (z : ℝ) := μ.withDensity (fun y => ENNReal.ofReal (F z y))
  have hFull (z : ℝ) (hz : 0 ≤ z) :
      Measurable (F z) ∧ (∀ y : ℝ, 0 ≤ y → 0 ≤ F z y) ∧
        IsResolvent P (reflectAtInf D.X z) q (V z) :=
    sourceInfimumUnrestrictedOccupationPositiveV1 Ω P D ψ W hψ hW q z hq hz
  obtain ⟨U, hU, hFin, hSupp, hSplit⟩ :=
    sourceInfimumOccupationUpperStopSplitV1 Ω P D q x a hq ha hx hxa
      (V x) (V a) (hFull x hx).2.2 (hFull a ha.le).2.2
  haveI : IsFiniteMeasure U := ⟨hFin⟩
  have hExit := (part_result8_10_ii_v2 Ω P D ψ W hψ hW q x a hq.le ha hx hxa.le)
  let r := Zscale q (W q) x / Zscale q (W q) a
  have hGuard : Zscale q (W q) a ≠ 0 := hExit.1
  have hCalc : (∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P) = r := hExit.2
  rw [hCalc] at hSplit
  have hr : 0 ≤ r := div_nonneg
    (reflectedZ_nonneg ψ (W q) q x (hW q hq.le) hq.le hx)
    (reflectedZ_nonneg ψ (W q) q a (hW q hq.le) hq.le ha.le)
  have hS : ENNReal.ofReal r • V a =
      μ.withDensity (fun y => ENNReal.ofReal (r * F a y)) := by
    unfold V
    rw [← withDensity_smul (ENNReal.ofReal r) (hFull a ha.le).1.ennreal_ofReal]
    congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hr]
  rw [hS] at hSplit
  have hNG : ∀ᵐ y ∂μ, 0 ≤ r * F a y :=
    (ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      mul_nonneg hr ((hFull a ha.le).2.1 y hy)
  have hDen := withDensityCancelAddedNonnegativeRealDensityV1 μ U
    (F x) (fun y => r * F a y) (hFull x hx).1 ((hFull a ha.le).1.const_mul r) hNG hSplit
  have hK : ∀ y : ℝ, F x y - r * F a y = W q (a-y) * r - W q (x-y) := by
    have hZR : r * Zscale q (W q) a = Zscale q (W q) x := by
      dsimp [r]
      exact div_mul_cancel₀ _ hGuard
    intro y
    calc
      F x y - r * F a y = (Zscale q (W q) x - r * Zscale q (W q) a) * T y +
          (W q (a-y) * r - W q (x-y)) := by unfold F; ring
      _ = _ := by rw [hZR, sub_self, zero_mul, zero_add]
  have hRest : U.restrict (Icc 0 a) = U :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff).2 hSupp)
  have hD : U = (volume.restrict (Ico 0 a)).withDensity
      (fun y => ENNReal.ofReal
        (W q (a-y) * Zscale q (W q) x / Zscale q (W q) a - W q (x-y))) := by
    rw [← hRest, hDen, restrict_withDensity measurableSet_Icc]
    have hSub : Icc (0 : ℝ) a ⊆ Ici 0 := fun _ h => h.1
    change ((volume.restrict (Ici (0 : ℝ))).restrict (Icc 0 a)).withDensity _ = _
    rw [Measure.restrict_restrict_of_subset hSub, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
    congr 1
    funext y
    rw [hK, mul_div_assoc]
  rw [← hD]
  exact hU
