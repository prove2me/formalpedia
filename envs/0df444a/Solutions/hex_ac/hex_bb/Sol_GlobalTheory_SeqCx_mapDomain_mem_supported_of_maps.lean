-- Prove2me | solution 1 for GlobalTheory.SeqCx.mapDomain_mem_supported_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:48:30.398132+00:00
-- url     : https://prove2.me/submissions/1ea56f37-2b3f-418d-b42d-581345f5c894

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
namespace GlobalTheory.SeqCx
theorem _root_.solution {V : Type} {A B : Set (List V)} (f : List V → List V)
    (h : ∀ l ∈ A, f l ∈ B) {x : List V →₀ ℤ}
    (hx : x ∈ Finsupp.supported ℤ ℤ A) : Finsupp.mapDomain f x ∈ Finsupp.supported ℤ ℤ B := by
  rw [Finsupp.mem_supported] at hx ⊢
  intro l hl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl)
  exact h a (hx ha)
end GlobalTheory.SeqCx
