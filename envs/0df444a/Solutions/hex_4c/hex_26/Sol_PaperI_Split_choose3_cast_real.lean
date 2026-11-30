-- Prove2me | solution 1 for PaperI.Split.choose3_cast_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:46:44.150045+00:00
-- url     : https://prove2.me/submissions/559d9872-c5da-46e6-adbc-02869333c856

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases n with ( _ | _ | _ | n ) <;> norm_num at *;
  rw [ Nat.cast_choose ] <;> try linarith;
  rw [ div_eq_div_iff ] <;> first | positivity | push_cast [ Nat.factorial ] ; ring;
end PaperI.Split
