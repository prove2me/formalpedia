-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.normal_of_le_sup_zhatField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:56.08901+00:00
-- url     : https://prove2.me/submissions/b2cd01c3-86db-4e3c-9d8f-8fc3d93f69d1

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Theorems.hex_00.hex_df.Thm_GroundTheory_Global_IdeleClassLimit_inf_ker_degree_le_of_le_sup_zhatField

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
variable (K L : FiniteSubfield)
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (hKL : K ≤ L) (hL : L.1 ≤ K.1 ⊔ zhatField) :
    (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal :=
  normal_of_unramified (d := degree)
    (IntermediateField.fixingSubgroup_le (show K.1 ≤ L.1 from hKL))
    (inf_ker_degree_le_of_le_sup_zhatField K L hL)
end GroundTheory.Global.IdeleClassLimit
