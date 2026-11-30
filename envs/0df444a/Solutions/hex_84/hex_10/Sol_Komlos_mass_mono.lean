-- Prove2me | solution 1 for Komlos.mass_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:37:49.143037+00:00
-- url     : https://prove2.me/submissions/a8657002-d8e9-47f7-b47f-f10abf3bc300

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Theorems.hex_87.hex_ff.Thm_Komlos_mass_add
public import Theorems.hex_95.hex_b9.Thm_Komlos_mass_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {P Q : E →₀ ℝ} (h : P ≤ Q) : mass P ≤ mass Q := by
  rw [← add_sub_cancel P Q, mass_add, le_add_iff_nonneg_right]
  apply mass_nonneg
  intro x
  exact sub_nonneg.mpr (Finsupp.le_def.1 h x)
end Komlos
