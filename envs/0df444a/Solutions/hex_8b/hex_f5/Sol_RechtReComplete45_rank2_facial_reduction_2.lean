-- Prove2me | solution 2 for RechtReComplete45.rank2_facial_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:31:30.678404+00:00
-- url     : https://prove2.me/submissions/47517b80-5d16-4edf-880b-aff016bd5bb7

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Theorems.hex_4c.hex_d4.Thm_RechtReComplete45_rank1_facial_reduction

open RechtReComplete45

theorem solution
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w1 w2 : V) (h_ker1 : ∀ y, Q w1 y = 0) (h_ker2 : ∀ y, Q w2 y = 0)
    (v u : V) (c1 c2 : Int) (h_decomp : v = add (add u (smul c1 w1)) (smul c2 w2)) :
    Q v v = Q u u := by
  have step1 : Q v v = Q (add u (smul c1 w1)) (add u (smul c1 w1)) :=
    rank1_facial_reduction Q add smul h_sym h_add_l h_smul_l w2 h_ker2 v (add u (smul c1 w1)) c2 h_decomp
  rw [step1]
  exact rank1_facial_reduction Q add smul h_sym h_add_l h_smul_l w1 h_ker1 (add u (smul c1 w1)) u c1 rfl
