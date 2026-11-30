-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.integ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:31.229262+00:00
-- url     : https://prove2.me/submissions/f9403a57-ebb9-44ae-9eb0-969605694fff

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (B1b' : B1b) (B1c' : B1c) (B6' : B6) {k : ℕ} (hk : 4 ≤ k) {f : P → ℂ}
    (hc : Continuous f) {C : ℝ} (hC : ∀ z : P, ‖f z‖ * |z.1.im| ^ ((k : ℝ) / 2) ≤ C) (z : P) :
    Integrable (fun w => q1 k z w * f w) := by
  obtain ⟨C6, hC6⟩ := B6' k hk
  have hkap_cont : Continuous (fun w => kap z w) :=
    B1c'.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have hqc : Continuous (fun w => q1 k z w) :=
    (B1b'.2.2.2.2.2.2.2.1 k).comp (continuous_const.prodMk continuous_id)
  have hbnd_int : Integrable (fun w => kap z w ^ ((k : ℝ) / 2)) := by
    have hm : Continuous (fun w => kap z w ^ ((k : ℝ) / 2)) :=
      hkap_cont.rpow_const (fun _ => Or.inr (by positivity))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (B1c'.1 z w).1 _)]
    exact lt_of_le_of_lt (hC6 z).1 ENNReal.coe_lt_top
  have hz : 0 < |z.1.im| := abs_pos.mpr z.2
  have hA : 0 ≤ ((k : ℝ) - 1) / (4 * π) := by
    apply div_nonneg _ (by positivity)
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine (hbnd_int.const_mul (((k : ℝ) - 1) / (4 * π) * C / |z.1.im| ^ ((k : ℝ) / 2))).mono'
    (hqc.mul hc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  have h6 := B1b'.2.2.2.2.2.1 k z w (by omega)
  have hze : 0 < |z.1.im| ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hz _
  have hkp : 0 ≤ kap z w ^ ((k : ℝ) / 2) := Real.rpow_nonneg (B1c'.1 z w).1 _
  have hq : ‖q1 k z w‖ = ((k : ℝ) - 1) / (4 * π) * kap z w ^ ((k : ℝ) / 2) * |w.1.im| ^ ((k : ℝ) / 2)
      / |z.1.im| ^ ((k : ℝ) / 2) := by
    rw [eq_div_iff hze.ne']; exact h6
  rw [norm_mul, hq]
  calc ((k : ℝ) - 1) / (4 * π) * kap z w ^ ((k : ℝ) / 2) * |w.1.im| ^ ((k : ℝ) / 2)
        / |z.1.im| ^ ((k : ℝ) / 2) * ‖f w‖
      = (((k : ℝ) - 1) / (4 * π) * kap z w ^ ((k : ℝ) / 2) / |z.1.im| ^ ((k : ℝ) / 2)) *
          (‖f w‖ * |w.1.im| ^ ((k : ℝ) / 2)) := by ring
    _ ≤ (((k : ℝ) - 1) / (4 * π) * kap z w ^ ((k : ℝ) / 2) / |z.1.im| ^ ((k : ℝ) / 2)) * C :=
        mul_le_mul_of_nonneg_left (hC w) (div_nonneg (mul_nonneg hA hkp) hze.le)
    _ = ((k : ℝ) - 1) / (4 * π) * C / |z.1.im| ^ ((k : ℝ) / 2) * kap z w ^ ((k : ℝ) / 2) := by ring
end UpperTheory.Esk.ReproducingFormulaLemmas
