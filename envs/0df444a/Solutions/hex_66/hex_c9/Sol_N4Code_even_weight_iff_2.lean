-- Prove2me | solution 2 for N4Code.even_weight_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:52.831843+00:00
-- url     : https://prove2.me/submissions/18bf08cc-0d12-42ea-9ef6-730d69050b4c

import Definitions.hex_4e.hex_41.Def_N4Code_Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
set_option autoImplicit true
open scoped BigOperators
open N4Code
set_option maxRecDepth 1000000
theorem solution {a b : ℕ} (h : b = a ∨ b = 4 - a) (ha4 : a ≤ 4) (hb4 : b ≤ 4) :
    Even b ↔ Even a := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Even; first | tauto | simp_all | grind | aesop)
