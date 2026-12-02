-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_proof_b67838553dfb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:57:44.714681+00:00
-- url     : https://prove2.me/submissions/fd7b7862-dfdc-4548-91dd-d1453ec8d1c8

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
import Theorems.hex_43.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799
import Theorems.hex_0b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
import Theorems.hex_e5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
import Theorems.hex_b0.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303
import Theorems.hex_c1.hex_14.Thm_P2M_GroundTheory_Heights__Heights_normSqSum_nonneg_226d948ae638
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ENNReal
open MeasureTheory Set
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.FSInv
namespace AmbChart
theorem _root_.solution (hL : LinChange.Statement) (hR : Radial.Statement) : AmbChart.Statement := by
  intro N i f hf
  have hlin := measurable_lineOf (N := N)
  have hdens : Measurable fun v : Fin (N + 1) → ℂ => ENNReal.ofReal (ambDensity v) := by
    unfold ambDensity normSq2; fun_prop
  rw [ambMeasure, lintegral_withDensity_eq_lintegral_mul _ hdens
    (show Measurable fun v => f (lineOf v) from hf.comp hlin)]
  set G : (Fin (N + 1) → ℂ) → ℝ≥0∞ := fun v => ENNReal.ofReal (ambDensity v) * f (lineOf v) with hGdef
  have hG : Measurable G := hdens.mul (hf.comp hlin)
  change ∫⁻ v, G v = _
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) i
  have he : ∀ t w, e.symm (t, w) = Fin.insertNth i t w := fun t w => rfl
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) i).symm.lintegral_comp_emb
    e.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod (fun p => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  set F : ℂ → (Fin N → ℂ) → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal (‖t‖ ^ (2 * N) * (1 / (1 + ‖t‖ ^ 2 * (1 + normSqSum z)) ^ (N + 2))) with hFdef
  have hF : Measurable (Function.uncurry F) := by
    simp only [hFdef, normSqSum]; fun_prop
  have key : ∀ t : ℂ, t ≠ 0 → ∫⁻ w, G (e.symm (t, w)) = ∫⁻ z, F t z * f (chartInv i z) := by
    intro t ht
    have hdet : LinearMap.det (t • LinearMap.id : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) = t ^ N := by
      rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one]
    rw [hL N (t • LinearMap.id) (by rw [hdet]; exact pow_ne_zero _ ht) (fun w => G (e.symm (t, w)))
      (hG.comp (e.symm.measurable.comp measurable_prodMk_left)), hdet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    simp only [LinearMap.smul_apply, LinearMap.id_apply, he, hGdef, hFdef,
      insertNth_smul_chartVec]
    have hv : t • chartVec i z ≠ 0 := smul_ne_zero ht (chartVec_ne_zero i z)
    have hline : lineOf (t • chartVec i z) = chartInv i z := by
      rw [lineOf_of_ne hv, chartInv, Projectivization.mk_eq_mk_iff']
      exact ⟨t, rfl⟩
    have hnorm : Complex.normSq (t ^ N) = ‖t‖ ^ (2 * N) := by
      rw [Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
    rw [hline, ← mul_assoc, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), hnorm, ambDensity,
      normSq2_smul, normSq2_chartVec]
    rfl
  rw [lintegral_congr_ae ((Measure.ae_ne volume (0 : ℂ)).mono fun t ht => key t ht),
    lintegral_lintegral_swap (hF.mul (hf.comp ((measurable_chartInv i).comp measurable_snd))).aemeasurable]
  rw [← lintegral_const_mul _ (show Measurable fun z : Fin N → ℂ =>
    f (chartInv i z) * ENNReal.ofReal (1 / (1 + normSqSum z) ^ (N + 1)) from
      (hf.comp (measurable_chartInv i)).mul (by unfold normSqSum; fun_prop))]
  refine lintegral_congr fun z => ?_
  rw [lintegral_mul_const _ (show Measurable fun t => F t z from hF.comp measurable_prodMk_right)]
  have hs : 0 < 1 + normSqSum z := by linarith [normSqSum_nonneg z]
  simp only [hFdef]
  rw [hR N _ hs]
  ring
end AmbChart
end GroundTheory.Heights₂.Heights.FSInv
