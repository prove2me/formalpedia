-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.ker_reciprocityLimit_eq_iInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:05.766128+00:00
-- url     : https://prove2.me/submissions/353850ce-aeb3-40b6-9921-263b85071f66

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_bd.hex_1a.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_ker_reciprocityLimit
import Theorems.hex_ec.hex_82.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_normGroup_maxAbelian
import Theorems.hex_e7.hex_b4.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_maxAbelian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable (K : OpenSubgroup G)
variable {K}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution :
    (D.reciprocityLimit hax K).ker = ⨅ L : {L : OpenSubgroup G // L ≤ K}, normGroup A K L.1 := by
  rw [ker_reciprocityLimit]
  refine le_antisymm (le_iInf fun L => ?_) (le_iInf fun L => iInf_le_of_le ⟨L.1, L.2.le⟩ le_rfl)
  rw [← D.normGroup_maxAbelian hax L.2]
  exact iInf_le_of_le ⟨maxAbelian L.2, isAbelianExtension_maxAbelian L.2⟩ le_rfl
end GroundTheory.LocalField.Abstract.ClassFieldData
