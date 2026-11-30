-- Prove2me | solution 1 for Nikodym.isNikodym_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:39.498934+00:00
-- url     : https://prove2.me/submissions/baa0ebdb-7025-4b4c-aaad-1f5b0dd1f548

import Mathlib
import Definitions.hex_71.hex_96.Def_Nikodym_Definition

set_option autoImplicit true
open Nikodym
namespace Nikodym
theorem _root_.solution {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    IsNikodym (Finset.univ : Finset (Fin n → F)) := fun _ ↦
  ⟨Pi.single ⟨0, hn⟩ 1, by simp, fun _ _ ↦ Finset.mem_univ _⟩
end Nikodym
