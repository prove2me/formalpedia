-- Prove2me | solution 1 for GroundTheory.LocalField.artinOfEmbedding_algEquiv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:05.443699+00:00
-- url     : https://prove2.me/submissions/d248b9fa-7898-4027-ab8b-13585e068038

import Mathlib
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
import Theorems.hex_f8.hex_52.Thm_GroundTheory_LocalField_apply_artinOfEmbedding
import Theorems.hex_a7.hex_6b.Thm_GroundTheory_LocalField_localArtinMap_algEquiv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable {Ω' : Type*} [Field Ω'] [Algebra K Ω'] [IsSepClosure K Ω']
namespace GroundTheory.LocalField
theorem _root_.solution (ε : Ω ≃ₐ[K] Ω') (ι : L →ₐ[K] Ω) :
    artinOfEmbedding ((ε : Ω →ₐ[K] Ω').comp ι) = artinOfEmbedding ι := by
  ext x z
  have key : ((ε : Ω →ₐ[K] Ω').comp ι) (artinOfEmbedding ((ε : Ω →ₐ[K] Ω').comp ι) x z) =
      ((ε : Ω →ₐ[K] Ω').comp ι) (artinOfEmbedding ι x z) := by
    rw [apply_artinOfEmbedding]
    change _ = ε (ι (artinOfEmbedding ι x z))
    rw [apply_artinOfEmbedding, localArtinMap_algEquiv_apply]
    rfl
  exact ((ε : Ω →ₐ[K] Ω').comp ι).injective key
end GroundTheory.LocalField
