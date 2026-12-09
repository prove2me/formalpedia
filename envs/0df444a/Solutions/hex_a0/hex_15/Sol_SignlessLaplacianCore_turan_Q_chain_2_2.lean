-- Prove2me | solution 2 for SignlessLaplacianCore.turan_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:19:15.319471+00:00
-- url     : https://prove2.me/submissions/99cd26ef-0c70-4db1-b1c9-c4577963a06c

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n m : Nat) :
    (n - 1) * m ∣ (n - 1) * (m * m) := by
  refine ⟨m, ?_⟩
  rw [Nat.mul_assoc]
