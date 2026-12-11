-- Prove2me | solution 1 for FunctionalBatchCodes.T05_f4_field_axioms_and_char2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:15:32.539654+00:00
-- url     : https://prove2.me/submissions/ca36fae7-1b40-4e78-b7a2-c20ece9c95d4

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    (∀ a b : Fin 4, f4Add a b = f4Add b a) ∧
    (∀ a b c : Fin 4, f4Add (f4Add a b) c = f4Add a (f4Add b c)) ∧
    (∀ a : Fin 4, f4Add a a = 0) ∧
    (∀ a b c : Fin 4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c)) ∧
    (∀ a : Fin 4, a ≠ 0 → f4Mul a (f4Inv a) = 1) := by
  decide
