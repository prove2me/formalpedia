-- Prove2me | solution 1 for GlobalTheory.QCoh.exists_isIrreducible_inter_open_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:18.317604+00:00
-- url     : https://prove2.me/submissions/82b6da9b-e853-4dfb-9ab2-dc47b2a23d73

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator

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
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory GlobalTheory.QCoh
namespace GlobalTheory.QCoh
theorem _root_.solution {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {T : Set α} (hT : IsClosed T) (hne : T.Nonempty) :
    ∃ Z : Set α, IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ T ∧
      ∃ U : Set α, IsOpen U ∧ (∃ x ∈ T, x ∈ U) ∧ T ∩ U ⊆ Z := by
  classical
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  have hSne : S.Nonempty := by
    obtain ⟨x, t, ht, -⟩ := hne
    exact ⟨t, ht⟩
  obtain ⟨Z, hZ⟩ := hS.exists_maximal hSne
  have hfin : (S \ {Z}).Finite := hS.diff
  refine ⟨Z, hc Z hZ.1, hi Z hZ.1, Set.subset_sUnion_of_mem hZ.1, (⋃₀ (S \ {Z}))ᶜ, ?_, ?_, ?_⟩
  · rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion fun t ht => hc t ht.1
  · by_contra h
    have hsub : Z ⊆ ⋃₀ (hfin.toFinset : Set (Set α)) := fun x hx => by
      rw [hfin.coe_toFinset]
      by_contra hx'
      exact h ⟨x, Set.subset_sUnion_of_mem hZ.1 hx, hx'⟩
    obtain ⟨z, hz, hZz⟩ := isIrreducible_iff_sUnion_isClosed.1 (hi Z hZ.1) hfin.toFinset
      (fun z hz => hc z (hfin.mem_toFinset.1 hz).1) hsub
    have hz' := hfin.mem_toFinset.1 hz
    exact hz'.2 (le_antisymm (hZ.2 hz'.1 hZz) hZz)
  · rintro x ⟨⟨t, ht, hxt⟩, hx⟩
    by_contra hxZ
    exact hx ⟨t, ⟨ht, fun e => hxZ ((show t = Z from e) ▸ hxt)⟩, hxt⟩
end GlobalTheory.QCoh
