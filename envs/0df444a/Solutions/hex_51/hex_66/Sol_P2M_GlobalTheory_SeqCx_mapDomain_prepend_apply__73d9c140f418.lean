-- Prove2me | solution 1 for P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:49:16.575995+00:00
-- url     : https://prove2.me/submissions/fbd070db-aa73-4a8e-aa5a-3c49024904a4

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
theorem _root_.solution {V : Type} (τ : List V) (y : List V →₀ ℤ) (l : List V) :
    Finsupp.mapDomain (fun w => τ ++ w) y l = if τ <+: l then y (l.drop τ.length) else 0 := by
  by_cases h : τ <+: l
  · obtain ⟨u, rfl⟩ := h
    rw [if_pos (List.prefix_append τ u)]
    have hinj : Function.Injective (fun w : List V => τ ++ w) := fun a b hab => List.append_cancel_left hab
    rw [Finsupp.mapDomain_apply hinj y u]
    simp
  · rw [if_neg h, Finsupp.mapDomain_notin_range]
    rintro ⟨u, rfl⟩
    exact h (List.prefix_append τ u)
end GlobalTheory.SeqCx
