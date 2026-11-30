-- Prove2me | solution 1 for N4Code.Equivalent_swap12Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:58:10.795284+00:00
-- url     : https://prove2.me/submissions/fadec12f-1d4c-488a-b761-fff4ae558d2e

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (swap12Code C) := by
  refine ⟨swap12, Equiv.refl (Fin n), (fun _ => false), ?_⟩
  intro t
  simp [swap12Code]
end N4Code
