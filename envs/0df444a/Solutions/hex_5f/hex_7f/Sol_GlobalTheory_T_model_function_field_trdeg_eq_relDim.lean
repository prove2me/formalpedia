-- Prove2me | solution 1 for GlobalTheory.T.model_function_field_trdeg_eq_relDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:58:09.489398+00:00
-- url     : https://prove2.me/submissions/c6fc5864-e414-4ac3-b620-9452ca5975ef

import Mathlib
import Definitions.hex_4e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDim
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Definitions.hex_4b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDimStatement
import Theorems.hex_cb.hex_9d.Thm_GlobalTheory_Vert_Model_trdeg_fnFld_eq_relDim_ofResidue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Z : GlobalTheory.Vert.Model O), letI := Z.fnConst.toAlgebra; Algebra.trdeg O Z.fnFld = Z.relDim := by
  first | exact @GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim_ofResidue | exact GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim_ofResidue | (intros; apply GlobalTheory.Vert.Model.trdeg_fnFld_eq_relDim_ofResidue <;> assumption)
end _root_.GlobalTheory.T
