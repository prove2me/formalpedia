-- Prove2me | solution 1 for NUS.hasNoUniqueSum_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:49:15.783382+00:00
-- url     : https://prove2.me/submissions/eb3ee66f-5e34-4c33-9184-b9aaa94793a1

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs

set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]
namespace NUS
theorem _root_.solution : HasNoUniqueSum (∅ : Finset G) := by
  rintro t ⟨hcard, hmem⟩
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp hcard
  exact absurd (hmem x (by simp)) (by simp)
end NUS
