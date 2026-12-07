-- Prove2me | solution 1 for GroundTheory.Global.exists_le_rayClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:06.966239+00:00
-- url     : https://prove2.me/submissions/0f5c7b3a-0a83-4136-b6fa-053cbce8c04b

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_95.hex_0e.Thm_GroundTheory_Global_IdeleClassGroup_exists_map_congruenceSubgroup_le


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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ 𝔪 : Modulus K, L ≤ 𝔪.rayClassField Ω := by
  obtain ⟨𝔪, -, hle⟩ := IdeleClassGroup.exists_map_congruenceSubgroup_le _
    (isOpen_range_ideleClassNorm (K := K) (L := L))
  refine ⟨𝔪, (range_ideleClassNorm_le_range_iff L (𝔪.rayClassField Ω)).1 ?_⟩
  rw [𝔪.range_ideleClassNorm_rayClassField Ω]
  exact hle
end GroundTheory.Global
