-- Prove2me | solution 1 for Nikodym.IsNikodym.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:50.8925+00:00
-- url     : https://prove2.me/submissions/6391d542-84dd-441a-a8c9-c75f2c0d1c7f

import Mathlib
import Definitions.hex_71.hex_96.Def_Nikodym_Definition

set_option autoImplicit true
open Nikodym
namespace Nikodym
namespace IsNikodym
theorem _root_.solution {F : Type*} [Field F] [Fintype F] {n : ℕ} {S T : Finset (Fin n → F)}
    (hS : IsNikodym S) (hST : S ⊆ T) : IsNikodym T := fun x ↦
  let ⟨v, hv, h⟩ := hS x
  ⟨v, hv, fun t ht ↦ hST (h t ht)⟩
end IsNikodym
end Nikodym
