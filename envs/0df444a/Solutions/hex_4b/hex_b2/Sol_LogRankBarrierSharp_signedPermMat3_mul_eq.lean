-- Prove2me | solution 1 for LogRankBarrierSharp.signedPermMat3_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:54:36.400892+00:00
-- url     : https://prove2.me/submissions/c447e120-e90c-40ab-bb78-2a4e014a9f42

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (p q : Nat × Nat × Nat) (s t : Int × Int × Int)
    (hp : p ∈ b3Perms) (hq : q ∈ b3Perms) :
    Mat3Int.mul (signedPermMat3 p s.1 s.2.1 s.2.2) (signedPermMat3 q t.1 t.2.1 t.2.2) =
    signedPermMat3 (permComp p q) (signComp p s t).1 (signComp p s t).2.1 (signComp p s t).2.2 := by
  rcases s with ⟨s0, s1, s2⟩
  rcases t with ⟨t0, t1, t2⟩
  simp only [b3Perms, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [signedPermMat3, Mat3Int.mul, permComp, signComp, permApply, signApply];
     simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add])
