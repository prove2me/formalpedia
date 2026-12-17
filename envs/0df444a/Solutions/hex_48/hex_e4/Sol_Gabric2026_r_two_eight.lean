-- Prove2me | solution 1 for Gabric2026.r_two_eight
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:32:30.087729+00:00
-- url     : https://prove2.me/submissions/6a18c595-d1a9-4fac-9d95-170a412f55b9

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

set_option autoImplicit false

namespace Gabric2026.R28

/-- All words of length `n` over `Fin 2`, as an explicit list. -/
def words : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (words n).map (List.cons 0) ++ (words n).map (List.cons 1)

/-- Counting words `Fin n → Fin 2` with a property equals counting the explicit list. -/
theorem card_filter_ofFn_eq_countP (n : ℕ) (P : List (Fin 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w : Fin n → Fin 2 => P (List.ofFn w))).card =
      (words n).countP (fun w => decide (P w)) := by
  induction n generalizing P with
  | zero =>
    by_cases h : P [] <;> simp [words, h]
  | succ n ih =>
    rw [Finset.card_filter, ← (Fin.consEquiv (fun _ => Fin 2)).sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, ← Finset.card_filter, ih (fun w => P (0 :: w)),
      ih (fun w => P (1 :: w))]
    simp [words, List.countP_append, List.countP_map, Function.comp_def]

end Gabric2026.R28

open Gabric2026 in
theorem solution : R 2 8 = 252 := by
  rw [R, Gabric2026.R28.card_filter_ofFn_eq_countP 8 IsRich]
  decide +kernel
