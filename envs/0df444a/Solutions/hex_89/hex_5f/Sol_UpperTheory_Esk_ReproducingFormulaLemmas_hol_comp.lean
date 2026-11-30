-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.hol_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:08.651907+00:00
-- url     : https://prove2.me/submissions/f6eb71e6-e578-493b-9ca6-3a1fa57b120b

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
import Theorems.hex_ed.hex_ce.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendHalfPlane_coe_point
import Theorems.hex_6a.hex_b1.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendHalfPlane_of_im_ne_zero
import Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul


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
theorem _root_.solution (g : GL (Fin 2) ℝ) (k : ℕ) {f : P → ℂ} (hf : Hol1 f) :
    Hol1 (fun w => f (g • w) / j1 k g w) := by
  have hc0 : ((|g.val.det| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr g.det_ne_zero) _).ne'
  have hnum : Differentiable ℂ (num g) := by
    intro t; unfold num; fun_prop
  have hden : Differentiable ℂ (den g) := by
    intro t; unfold den; fun_prop
  have hmob : DifferentiableOn ℂ (fun t => num g t / den g t) {t : ℂ | t.im ≠ 0} :=
    fun t ht => ((hnum t).div (hden t) (den_ne g ht)).differentiableWithinAt
  have hmaps : Set.MapsTo (fun t => num g t / den g t) {t : ℂ | t.im ≠ 0} {t | t.im ≠ 0} := by
    intro t ht
    exact (g • mkP t ht).2
  have h1 : DifferentiableOn ℂ (fun t => ext1 f (num g t / den g t) /
      (den g t ^ k * ((|g.val.det| ^ (-(k : ℝ) / 2) : ℝ) : ℂ))) {t | t.im ≠ 0} := by
    refine (hf.comp hmob hmaps).div ?_ ?_
    · exact fun t _ => (((hden t).pow k).mul_const _).differentiableWithinAt
    · intro t ht; exact mul_ne_zero (pow_ne_zero _ (den_ne g ht)) hc0
  refine h1.congr ?_
  intro t ht
  rw [extendHalfPlane_of_im_ne_zero _ ht]
  show f (g • mkP t ht) / j1 k g (mkP t ht) = _
  rw [← extendHalfPlane_coe_point f (g • mkP t ht), coe_smul]
  rfl
end UpperTheory.Esk.ReproducingFormulaLemmas
