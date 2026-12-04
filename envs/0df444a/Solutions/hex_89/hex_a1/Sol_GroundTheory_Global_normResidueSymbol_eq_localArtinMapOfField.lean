-- Prove2me | solution 1 for GroundTheory.Global.normResidueSymbol_eq_localArtinMapOfField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:36.481818+00:00
-- url     : https://prove2.me/submissions/33f1248d-73a6-4278-8045-c82dc2c788b3

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_68.hex_53.Def_GroundTheory_LocalFields_LocalArtinAbstractField
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Theorems.hex_5d.hex_45.Thm_GroundTheory_Global_exists_mk_eq_localReciprocityLimit
import Theorems.hex_e4.hex_9b.Thm_GroundTheory_Global_residueEmbedding_normResidueSymbol
import Theorems.hex_f8.hex_52.Thm_GroundTheory_LocalField_apply_artinOfEmbedding
import Theorems.hex_e1.hex_34.Thm_GroundTheory_LocalField_localArtinMapOfField_eq_artinOfEmbedding
import Theorems.hex_51.hex_bf.Thm_GroundTheory_LocalField_localArtinMap_apply
import Theorems.hex_74.hex_12.Thm_GroundTheory_LocalField_topologicalAbelianizationEquiv_mk_apply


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
open LocalField
noncomputable section
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [CharZero k] {M : Type*} [Field M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M]
  [IsMulCommutative (M ≃ₐ[k] M)]
namespace GroundTheory.Global
theorem _root_.solution :
    have := isAbelianGalois_of_isGalois (k := k) (M := M)
    normResidueSymbol k M = localArtinMapOfField k M := by
  have := isAbelianGalois_of_isGalois (k := k) (M := M)
  ext x z
  obtain ⟨τ, hτ⟩ := exists_mk_eq_localReciprocityLimit (k := k) x
  apply (residueEmbedding k M).injective
  change residueEmbedding k M _ = residueEmbedding k M _
  rw [residueEmbedding_normResidueSymbol hτ,
    localArtinMapOfField_eq_artinOfEmbedding (residueEmbedding k M), apply_artinOfEmbedding,
    localArtinMap_apply, ← hτ, topologicalAbelianizationEquiv_mk_apply]
end GroundTheory.Global
