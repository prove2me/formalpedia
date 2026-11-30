-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.coord_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:44.045323+00:00
-- url     : https://prove2.me/submissions/11f5bdf2-25f1-41f5-bdfe-8b0732a98203

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_b8.hex_6c.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_lint_affine
import Theorems.hex_e1.hex_1a.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_nm_prob
import Theorems.hex_2c.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (μ : Measure V) [μ.IsAddHaarMeasure] (A : Fin (q + 1) → V ≃L[ℝ] V) (B : Set V)
    (h0 : μ B ≠ 0) (ht : μ B ≠ ⊤) {G : V → ℝ≥0∞} (hG : Measurable G) (τ : Fin (q + 1) → ℝ)
    (i : Fin (q + 1)) (hi : 1 / ((q : ℝ) + 1) ≤ τ i) :
    ∫⁻ y, G (∑ j, τ j • A j (y j)) ∂(Measure.pi fun _ : Fin (q + 1) => nm μ B) ≤
      (μ B)⁻¹ * ENNReal.ofReal (((q : ℝ) + 1) ^ Module.finrank ℝ V *
        |(LinearMap.det ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V))⁻¹|) * ∫⁻ x, G x ∂μ := by
  haveI := nm_prob μ B h0 ht
  set ν := nm μ B with hν
  set Ai : V →ₗ[ℝ] V := ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V) with hAi
  have hq : (0:ℝ) < (q:ℝ) + 1 := by positivity
  have hτpos : 0 < τ i := lt_of_lt_of_le (by positivity) hi
  set T : V →ₗ[ℝ] V := τ i • Ai with hT
  have hdetA : LinearMap.det Ai ≠ 0 := det_ne A i
  have hdetT : LinearMap.det T = τ i ^ Module.finrank ℝ V * LinearMap.det Ai := LinearMap.det_smul _ _
  have hdetT0 : LinearMap.det T ≠ 0 := by
    rw [hdetT]
    exact mul_ne_zero (pow_ne_zero _ hτpos.ne') hdetA
  have hcoef : ENNReal.ofReal |(LinearMap.det T)⁻¹| ≤
      ENNReal.ofReal (((q : ℝ) + 1) ^ Module.finrank ℝ V * |(LinearMap.det Ai)⁻¹|) := by
    apply ENNReal.ofReal_le_ofReal
    rw [hdetT, mul_inv, abs_mul, ← inv_pow, abs_pow, abs_inv, abs_of_pos hτpos]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply pow_le_pow_left₀ (inv_nonneg.2 hτpos.le)
    rw [inv_le_comm₀ hτpos hq]
    simpa [one_div] using hi
  set K : ℝ≥0∞ := (μ B)⁻¹ * ENNReal.ofReal (((q : ℝ) + 1) ^ Module.finrank ℝ V *
    |(LinearMap.det Ai)⁻¹|) * ∫⁻ x, G x ∂μ with hK
  have hFm : Measurable fun y : Fin (q + 1) → V => G (∑ j, τ j • A j (y j)) := by
    refine hG.comp (Continuous.measurable ?_)
    exact continuous_finset_sum _ fun j _ => continuous_const.smul ((A j).continuous.comp (continuous_apply j))
  have hinner : ∀ z : Fin q → V, ∫⁻ x, G (∑ j, τ j • A j (Fin.insertNth (α := fun _ => V) i x z j)) ∂ν ≤ K := by
    intro z
    have hrw : ∀ x : V, ∑ j, τ j • A j (Fin.insertNth (α := fun _ => V) i x z j) =
        T x + ∑ j, τ (i.succAbove j) • A (i.succAbove j) (z j) := by
      intro x
      rw [Fin.sum_univ_succAbove _ i]
      simp [hT, hAi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [hrw]
    calc ∫⁻ x, G (T x + ∑ j, τ (i.succAbove j) • A (i.succAbove j) (z j)) ∂ν
        ≤ (μ B)⁻¹ * ∫⁻ x, G (T x + ∑ j, τ (i.succAbove j) • A (i.succAbove j) (z j)) ∂μ := by
          rw [hν, nm, lintegral_smul_measure, smul_eq_mul]
          gcongr
          exact Measure.restrict_le_self
      _ = (μ B)⁻¹ * (ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ x, G x ∂μ) := by
          rw [lint_affine μ T hdetT0 _ hG]
      _ ≤ K := by
          rw [hK, mul_assoc]
          gcongr
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => ν) i).symm
  rw [← hmp.lintegral_comp hFm]
  rw [lintegral_prod_symm (fun a : V × (Fin q → V) => G (∑ j, τ j • A j ((MeasurableEquiv.piFinSuccAbove (fun _ => V) i).symm a j)))
    ((hFm.comp (MeasurableEquiv.measurable _)).aemeasurable)]
  calc _ ≤ ∫⁻ z : Fin q → V, K ∂(Measure.pi fun _ : Fin q => ν) := by
        refine lintegral_mono fun z => ?_
        simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using hinner z
    _ = K := by simp
end PositivityTheory.KB.LocalOverlapAverage.SimpM
