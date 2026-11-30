-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:13.515229+00:00
-- url     : https://prove2.me/submissions/93e39cfd-bfe6-4ef4-be09-f3083c3a2e86

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.SkewPair
theorem _root_.solution {A B X Y : GaloisField p q} (h : SkewPair data e A B X Y)
    {s : GaloisField p q} (hs : IsSquare s) (hs0 : s ≠ 0) :
    SkewPair data e (A * s) (B * s) (X * s ^ e) (Y * s ^ e) := by
  intro w hw hw0
  have g := h (s * w) (hs.mul hw) (mul_ne_zero hs0 hw0)
  rw [show A * (s * w) = A * s * w by ring, show B * (s * w) = B * s * w by ring,
    show X * (s * w) ^ e = X * s ^ e * w ^ e by rw [mul_pow]; ring,
    show Y * (s * w) ^ e = Y * s ^ e * w ^ e by rw [mul_pow]; ring] at g
  exact g
end PeterfalviProblem.SkewPair
