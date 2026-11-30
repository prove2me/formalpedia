-- Prove2me | solution 1 for GroundTheory.Global.restrictNormal_localSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:26.122172+00:00
-- url     : https://prove2.me/submissions/aefdc1ad-4c91-405e-8137-39c7e741dbb5

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Theorems.hex_bb.hex_b0.Thm_GroundTheory_Global_completionAlgHom_algebraMap
import Theorems.hex_d1.hex_c0.Thm_GroundTheory_Global_algebraMap_localSymbol_apply
import Theorems.hex_5d.hex_45.Thm_GroundTheory_Global_exists_mk_eq_localReciprocityLimit
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_6f.hex_c2.Thm_GroundTheory_Global_normResidueSymbol_spec
import Theorems.hex_e4.hex_9b.Thm_GroundTheory_Global_residueEmbedding_normResidueSymbol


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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable (v : HeightOneSpectrum (𝓞 K))
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
namespace GroundTheory.Global
theorem _root_.solution (x : (v.adicCompletion K)ˣ) :
    (localSymbol M v x).restrictNormal L = localSymbol L v x := by
  obtain ⟨u⟩ := nonempty_placesOver M v
  obtain ⟨τ, hτ⟩ := exists_mk_eq_localReciprocityLimit (k := v.adicCompletion K) x
  have key : ∀ l : L,
      localSymbol M v x (algebraMap L M l) = algebraMap L M (localSymbol L v x l) := by
    intro l
    apply (algebraMap M (u.1.adicCompletion M)).injective
    apply (residueEmbedding (v.adicCompletion K) (u.1.adicCompletion M)).toRingHom.injective
    change residueEmbedding _ _ (algebraMap M _ (localSymbol M v x (algebraMap L M l))) =
      residueEmbedding _ _ (algebraMap M _ (algebraMap L M (localSymbol L v x l)))
    rw [algebraMap_localSymbol_apply M v u, residueEmbedding_normResidueSymbol hτ,
      ← completionAlgHom_algebraMap, ← completionAlgHom_algebraMap,
      algebraMap_localSymbol_apply L v (belowPlace L M v u)]
    exact (normResidueSymbol_spec
      ((residueEmbedding (v.adicCompletion K) (u.1.adicCompletion M)).comp
        (completionAlgHom L M v u)) hτ _).symm
  ext l
  apply (algebraMap L M).injective
  rw [AlgEquiv.restrictNormal_commutes, key]
end GroundTheory.Global
