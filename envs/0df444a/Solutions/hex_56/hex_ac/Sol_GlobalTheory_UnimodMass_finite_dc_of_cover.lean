-- Prove2me | solution 1 for GlobalTheory.UnimodMass.finite_dc_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T05:32:08.520011+00:00
-- url     : https://prove2.me/submissions/28617749-d4d3-4867-af12-2fe4f2dea69d

import Mathlib
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DoubleCosetSetoidRelIffMem
import Definitions.hex_c6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDcOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnimodMass
variable {G : Type*} [Group G]
namespace GlobalTheory.UnimodMass
theorem _root_.solution {Γ K : Subgroup G} (hT : ∃ T : Finset G, ∀ g, ∃ γ ∈ Γ, ∃ t ∈ T, ∃ κ ∈ K, g = γ * t * κ) :
    Finite (DC Γ K) := by
  obtain ⟨T, hT⟩ := hT
  refine Finite.of_surjective (fun t : T => (Quotient.mk'' (t : G) : DC Γ K)) ?_
  rintro ⟨g⟩
  obtain ⟨γ, hγ, t, ht, κ, hκ, e⟩ := hT g
  refine ⟨⟨t, ht⟩, Quotient.sound' ⟨γ, hγ, κ, hκ, e⟩⟩
end GlobalTheory.UnimodMass
