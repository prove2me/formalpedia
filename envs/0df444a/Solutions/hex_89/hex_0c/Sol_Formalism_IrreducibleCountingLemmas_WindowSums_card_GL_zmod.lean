-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.card_GL_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:35:36.754464+00:00
-- url     : https://prove2.me/submissions/a3f734da-c4cb-496a-9d1c-8b293f4ead6d

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution (q r : ℕ) [Fact q.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin r) (ZMod q)) =
      ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [Matrix.card_GL_field, ZMod.card]
  exact Fin.prod_univ_eq_prod_range (fun i => q ^ r - q ^ i) r
end Formalism.IrreducibleCountingLemmas.WindowSums
