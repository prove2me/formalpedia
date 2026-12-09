-- Prove2me | solution 1 for SimplicialHodgeSNFCore.multipartite_k0_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:11:08.15807+00:00
-- url     : https://prove2.me/submissions/f865c5b3-ec55-4270-947f-0e2a21298c4a

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (r m : Nat) :
    (r - 1) * m ∣ r * ((r - 1) * m) * m := by
  exact ⟨r * m, by
    calc r * ((r - 1) * m) * m = ((r - 1) * m) * r * m := by rw [Nat.mul_comm r ((r - 1) * m)]
      _ = ((r - 1) * m) * (r * m) := Nat.mul_assoc _ r m⟩
