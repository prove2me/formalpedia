-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.subst_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:36:06.289061+00:00
-- url     : https://prove2.me/submissions/c796d192-c367-4494-9867-a6d2ec38439a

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
theorem _root_.solution {ι : Type*} (h : PowerSeries ℤ_[l]) (hs : HasSubst h) (t : Finset ι)
    (f : ι → PowerSeries ℤ_[l]) : subst h (∏ i ∈ t, f i) = ∏ i ∈ t, subst h (f i) := by
  rw [← coe_substAlgHom hs, map_prod]
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
