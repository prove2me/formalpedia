-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.normTateZero_normClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:28:47.61609+00:00
-- url     : https://prove2.me/submissions/dd7ae517-8e80-4417-8147-97ff1547e4e2

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Theorems.hex_1f.hex_29.Thm_GroundTheory_LocalField_Abstract_normTateZero_mk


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
variable {K L K' L' : FiniteSubfield} [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [hKL' : Fact (K' ≤ L')]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]
omit [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (hK : K ≤ K') (hL : L ≤ L') (c : IdeleClassGroup K'.1) :
    normTateZero (openSubgroup_le hK) (openSubgroup_le hL) (openSubgroup_le hKL'.out)
        (openSubgroup_le hKL.out) (normClass K' L' c) =
      normClass K L (FiniteSubfield.ideleClassNorm hK c) := by
  change normTateZero (openSubgroup_le hK) (openSubgroup_le hL) (openSubgroup_le hKL'.out)
      (openSubgroup_le hKL.out) (QuotientGroup.mk (fixedEquiv K' c)) =
    QuotientGroup.mk (fixedEquiv K (FiniteSubfield.ideleClassNorm hK c))
  rw [normTateZero_mk]
  exact congrArg _ (norm_fixedEquiv hK c)
end GroundTheory.Global.IdeleClassLimit
