-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:39:29.40747+00:00
-- url     : https://prove2.me/submissions/a87db6ac-a0b1-4460-9930-60d8ff1c7fe4

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_9a.hex_a4.Thm_PeterfalviProblem_SkewPair_rescale

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.FrobFam
theorem _root_.solution {A B X Y : GaloisField p q} (h : FrobFam data e A B X Y)
    {s : GaloisField p q} (hs : IsSquare s) (hs0 : s ≠ 0) :
    FrobFam data e (A * s) (B * s) (X * s ^ e) (Y * s ^ e) := by
  intro j
  rw [mul_pow, mul_pow, show (X * s ^ e) ^ p ^ j = X ^ p ^ j * (s ^ p ^ j) ^ e by
      rw [mul_pow, pow_right_comm s e (p ^ j)],
    show (Y * s ^ e) ^ p ^ j = Y ^ p ^ j * (s ^ p ^ j) ^ e by
      rw [mul_pow, pow_right_comm s e (p ^ j)]]
  exact (h j).rescale (hs.pow _) (pow_ne_zero _ hs0)
end PeterfalviProblem.FrobFam
