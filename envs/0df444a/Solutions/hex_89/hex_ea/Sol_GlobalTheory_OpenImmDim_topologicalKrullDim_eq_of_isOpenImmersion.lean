-- Prove2me | solution 1 for GlobalTheory.OpenImmDim.topologicalKrullDim_eq_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T20:39:15.50478+00:00
-- url     : https://prove2.me/submissions/7f303fe9-52d4-435f-9f3f-a99a1921cc99

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrict
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfOpenImmersionIntegralSche
import Theorems.hex_9a.hex_ad.Thm_GlobalTheory_OpenDim_topologicalKrullDim_open
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.OpenImmDim
namespace GlobalTheory.OpenImmDim
theorem _root_.solution : ∀ (F : Type) [Field F] (X V : Scheme.{0})
    [IsIntegral X] (p : X ⟶ Sp F) (ℓ : V ⟶ X) [LocallyOfFiniteType p] [IsOpenImmersion ℓ]
    [Nonempty V], topologicalKrullDim V = topologicalKrullDim X := by
  intro F _ X V _ p ℓ _ _ _
  have hne : ((ℓ.opensRange : X.Opens) : Set X).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨ℓ v, by rw [Scheme.Hom.coe_opensRange]; exact ⟨v, rfl⟩⟩
  rw [← GlobalTheory.OpenDim.topologicalKrullDim_open F p ℓ.opensRange hne]
  exact (GlobalTheory.topologicalKrullDim_eq_of_isEmbedding ℓ.isOpenEmbedding.isEmbedding
    (by rw [Scheme.Hom.coe_opensRange])).symm
end GlobalTheory.OpenImmDim
