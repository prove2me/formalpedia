-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_ideleClassNorm_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:43.064348+00:00
-- url     : https://prove2.me/submissions/28b0ccfd-807d-4465-92a8-8cd111c5d85b

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Theorems.hex_c5.hex_36.Thm_GroundTheory_Global_IdeleClassLimit_exists_abstractSymbol_eq
import Theorems.hex_1c.hex_dd.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm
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
open FiniteSubfield
variable {K L K' L' : FiniteSubfield} [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [hKL' : Fact (K' ≤ L')]
  [(L'.1.fixingSubgroup.subgroupOf K'.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution [hK : Fact (K ≤ K')] [Fact (L ≤ L')] [Fact (K ≤ L')]
    (c : IdeleClassGroup K'.1) :
    abstractSymbol K L (FiniteSubfield.ideleClassNorm hK.out c) =
      Abelianization.map ((AlgEquiv.restrictNormalHom (F := K.1) (K₁ := L'.1) L.1).comp
        (restrictScalarsHom (L' := L'.1) K.1)) (abstractSymbol K' L' c) := by
  obtain ⟨g, hg⟩ := exists_abstractSymbol_eq K' L' c
  rw [abstractSymbol_ideleClassNorm hK.out (Fact.out : L ≤ L') c g hg, hg, Abelianization.map_of]
  congr 1
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have h := congrArg (fun z : L'.1 ↦ (z : ℚ̄))
    (AlgEquiv.restrictNormal_commutes ((restrictHom g : L'.1 ≃ₐ[K'.1] L'.1).restrictScalars K.1) L.1 x)
  exact h.symm
end GroundTheory.Global.IdeleClassLimit
