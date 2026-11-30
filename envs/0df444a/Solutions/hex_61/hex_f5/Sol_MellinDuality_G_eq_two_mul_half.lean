-- Prove2me | solution 1 for MellinDuality.G_eq_two_mul_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:56:13.722934+00:00
-- url     : https://prove2.me/submissions/9eca85bc-24f5-438b-94bd-6962f836ad61

module
public import Definitions.hex_7f.hex_75.Def_MellinDuality_Defs
public import Definitions.hex_db.hex_1a.Def_MellinDuality_Half
public import Theorems.hex_a8.hex_4d.Thm_MellinDuality_parSign_neg
public import Theorems.hex_bd.hex_b4.Thm_MellinDuality_sum_univ_eq_sum_half
public import Theorems.hex_27.hex_a4.Thm_MellinDuality_apply_neg_of_odd
public import Theorems.hex_12.hex_37.Thm_MellinDuality_gi_im
public import Theorems.hex_10.hex_08.Thm_MellinDuality_gi_re
attribute [local simp] MellinDuality.gi_im
attribute [local simp] MellinDuality.gi_re



set_option autoImplicit true
@[expose] public section
public section
open MellinDuality
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type*} [CommRing R]
namespace MellinDuality
theorem _root_.solution (hp2 : p ≠ 2) (φ : MulChar (ZMod p) R) (hφ : φ (-1) = -1) :
    G φ = 2 * ∑ n ∈ half p, φ n * (parSign n : R) := by
  unfold G
  rw [sum_univ_eq_sum_half hp2 _ (by simp [MulChar.map_zero]), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0
  · subst hn; simp [MulChar.map_zero]
  · rw [apply_neg_of_odd φ hφ, parSign_neg hp2 hn]; push_cast; ring
end MellinDuality
