-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.wellFounded_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:17.308893+00:00
-- url     : https://prove2.me/submissions/7feec56b-f863-4cf7-bbcb-bb27667a759b

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution {α : Type} [PartialOrder α] (L : ℕ)
    (h : ∀ (m : ℕ) (N : Fin m → α), StrictMono N → m ≤ L) : WellFoundedLT α ∧ WellFoundedGT α := by
  constructor
  · refine ⟨RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩⟩
    have := h (L + 1) (fun i => f (L - i)) (fun i j hij => f.map_rel_iff.2 (by
      have := j.2; have : (i : ℕ) < j := hij; show L - (i : ℕ) > L - j; omega))
    omega
  · refine ⟨RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩⟩
    have := h (L + 1) (fun i => f i) (fun i j hij => f.map_rel_iff.2 hij)
    omega
end GlobalTheory.FiniteLengthCommutant
