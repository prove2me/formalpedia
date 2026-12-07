-- Prove2me | solution 2 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:42:17.791486+00:00
-- url     : https://prove2.me/submissions/9e762ead-5194-4fa3-9a2e-5a5fa829d022

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
theorem solution (c : IdeleClassGroup K.1) :
    abstractSymbol K L c = Abelianization.map (quotientGaloisEquiv K L).toMonoidHom
      ((reciprocityEquiv K L).symm (normClass K L c)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
