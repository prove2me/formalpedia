-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:06.005868+00:00
-- url     : https://prove2.me/submissions/8e273557-057e-42cf-84bc-e2b86b8f2953

import Mathlib
import Definitions.hex_8d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFormIntSlice
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_4f.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarIntChartChange
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_b4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLine
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_b5.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSlice
import Theorems.hex_62.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_linEval_smul_993a8307e27b
import Theorems.hex_09.hex_80.Thm_P2M_GroundTheory_Heights__Heights_mem_zeroSet_slice_iff_a3663d3a3383
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_PointLine_smul_mem_zeroSet_ab37cf5939d2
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {W : Ideal (MvPolynomial (Fin n) ℂ)} (hW : IsHomogIdeal W) (ℓ ℓ' x : Fin n → ℂ)
    (hx : x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ' - 1}) \ {x | linEval ℓ x = 0}) :
    (linEval ℓ x)⁻¹ • x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}) \ {x | linEval ℓ' x = 0} ∧
      (linEval ℓ' ((linEval ℓ x)⁻¹ • x))⁻¹ • ((linEval ℓ x)⁻¹ • x) = x := by
  obtain ⟨hxs, hx0⟩ := hx
  rw [mem_zeroSet_slice_iff] at hxs
  have hx0' : linEval ℓ x ≠ 0 := hx0
  refine ⟨⟨(mem_zeroSet_slice_iff W ℓ _).mpr ⟨PointLine.smul_mem_zeroSet hW hxs.1 _, ?_⟩, ?_⟩, ?_⟩
  · rw [linEval_smul, inv_mul_cancel₀ hx0']
  · simp only [Set.mem_ofPred_eq, linEval_smul, hxs.2, mul_one]
    exact inv_ne_zero hx0'
  · rw [linEval_smul, hxs.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hx0', one_smul]
end GroundTheory.Heights₂.Heights
