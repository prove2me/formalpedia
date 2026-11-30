-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:48:56.339805+00:00
-- url     : https://prove2.me/submissions/16b505e5-867b-4073-ada7-d8f7efb5dfd4

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (e s : ℕ) (h : e * s = l - 1) : ∃ ω : ℤ_[l], IsPrimitiveRoot ω s := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod l) (l - 1)
  have inj : Function.Injective (WittVector.teichmuller l : ZMod l →* WittVector l (ZMod l)) := by
    intro x y hxy
    have := congrArg (fun w => WittVector.coeff w 0) hxy
    simpa [WittVector.teichmuller_coeff_zero] using this
  have h1 := hζ.map_of_injective inj
  have h2 := h1.map_of_injective (f := WittVector.equiv l) (WittVector.equiv l).injective
  exact ⟨_, h2.pow (by omega) h.symm⟩
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
