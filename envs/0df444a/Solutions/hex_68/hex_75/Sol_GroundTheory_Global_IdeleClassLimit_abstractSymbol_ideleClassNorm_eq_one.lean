-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:32.93063+00:00
-- url     : https://prove2.me/submissions/1548a306-2b70-4ecf-abe7-572e3ef12e2b

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Theorems.hex_e1.hex_09.Thm_GroundTheory_Global_IdeleClassLimit_normClass_ideleClassNorm
import Theorems.hex_6c.hex_b3.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : IdeleClassGroup L.1) :
    abstractSymbol K L (FiniteSubfield.ideleClassNorm hKL.out c) = 1 := by
  rw [abstractSymbol_apply, normClass_ideleClassNorm, map_one, map_one]
end GroundTheory.Global.IdeleClassLimit
