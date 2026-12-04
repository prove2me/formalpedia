-- Prove2me | solution 1 for GlobalTheory.ProperFinite.support_pushforward_ssubset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:24.636628+00:00
-- url     : https://prove2.me/submissions/4b81ffb6-66a5-4c0f-b4f0-7a402483ac04

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_02.hex_2a.Thm_GlobalTheory_ProperFinite_notMem_support_of_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory GlobalTheory.ProperFinite
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ProperFinite
theorem _root_.solution (ι : X' ⟶ X) [IsClosedImmersion ι] (E : X'.Modules) [E.IsQuasicoherent]
    (h : VanishesSomewhere E) : support ((Scheme.Modules.pushforward ι).obj E) ⊂ Set.range ι := by
  obtain ⟨W, ⟨z, hz⟩, hW⟩ := h
  refine ⟨fun x hx => by_contra fun hx' => ?_, fun hle => ?_⟩
  · obtain ⟨V, hV, hxV, hle⟩ := exists_affine_mem_le
      (U := ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl⟩) x hx'
    have e : ι ⁻¹ᵁ V = ⊥ := le_bot_iff.1 fun y hy => (hle hy ⟨y, rfl⟩).elim
    have : Subsingleton Γ((Scheme.Modules.pushforward ι).obj E, V) := by
      change Subsingleton Γ(E, ι ⁻¹ᵁ V)
      exact hW _ (e ▸ bot_le) (hV.preimage ι)
    exact notMem_support_of_subsingleton _ hV hxV hx
  · obtain ⟨O, hO, e⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.1 W.isOpen
    obtain ⟨V, hV, hxV, hle'⟩ := exists_affine_mem_le (U := ⟨O, hO⟩) (ι z) (e.ge hz)
    have : Subsingleton Γ((Scheme.Modules.pushforward ι).obj E, V) := by
      change Subsingleton Γ(E, ι ⁻¹ᵁ V)
      exact hW _ (fun y hy => e.le (hle' hy)) (hV.preimage ι)
    exact notMem_support_of_subsingleton _ hV hxV (hle ⟨z, rfl⟩)
end GlobalTheory.ProperFinite
