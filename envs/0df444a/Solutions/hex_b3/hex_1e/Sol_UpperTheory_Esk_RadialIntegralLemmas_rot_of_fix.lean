-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.rot_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:27:44.263438+00:00
-- url     : https://prove2.me/submissions/4cb51e83-c64c-430a-be02-ace322d889b6

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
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
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (m : GL (Fin 2) ℝ) (hm : m • iP = iP) : m 1 1 = m 0 0 ∧ m 1 0 = -(m 0 1) := by
  have h := congrArg Subtype.val hm
  rw [coe_smul] at h
  have hd := den_ne m (z := iP.1) (by simp [iP])
  rw [div_eq_iff hd] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [num, den, iP] at h1 h2
  constructor <;> linarith
end UpperTheory.Esk.RadialIntegralLemmas
