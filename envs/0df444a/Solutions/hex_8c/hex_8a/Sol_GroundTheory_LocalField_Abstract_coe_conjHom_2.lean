-- Prove2me | solution 2 for GroundTheory.LocalField.Abstract.coe_conjHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:18.91263+00:00
-- url     : https://prove2.me/submissions/f5511f1d-84d9-4d27-be93-d51b30030a87

import Mathlib
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (σ : G) (K : OpenSubgroup G) (τ : (K : Subgroup G)) :
    ((conjHom σ K τ : ((conjOpen σ K : OpenSubgroup G) : Subgroup G)) : G) = σ * τ * σ⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
