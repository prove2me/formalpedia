-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.mem_placesOver_of_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:37.435911+00:00
-- url     : https://prove2.me/submissions/401a986c-e5d7-4aa9-a72b-f52c99b8e3bb

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
omit [NumberField K] [NumberField L]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) {w : InfinitePlace L}
    (h : σ • w ∈ v.placesOver L) : w ∈ v.placesOver L := by
  have := (σ⁻¹ • (⟨σ • w, h⟩ : v.placesOver L)).2
  rwa [InfinitePlace.coe_smul_placesOver, inv_smul_smul] at this
end GroundTheory.Global.IdeleGroup
