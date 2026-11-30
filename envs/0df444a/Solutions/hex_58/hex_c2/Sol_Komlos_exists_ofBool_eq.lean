-- Prove2me | solution 1 for Komlos.exists_ofBool_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:25.046456+00:00
-- url     : https://prove2.me/submissions/87e980fc-ed08-40a4-9d25-882bd3d41051

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
namespace Komlos
theorem _root_.solution {χ : n → ℝ} (hχ : IsColouring χ) : ∃ b, ofBool b = χ := by
  classical
  refine ⟨fun j ↦ decide (χ j = 1), ?_⟩
  funext j
  rcases hχ j with h | h <;> rw [ofBool, h] <;> norm_num
end Komlos
