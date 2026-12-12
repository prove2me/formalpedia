-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_ten_bitflip_iso
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:18:39.103504+00:00
-- url     : https://prove2.me/submissions/5577db8a-5435-49bd-81ae-ade082367ffa

theorem solution (u v ant : Nat) :
    (u ^^^ 1) ^^^ (v ^^^ 1) = u ^^^ v ∧ (u ^^^ 1) ^^^ ant = (u ^^^ ant) ^^^ 1 := by
  constructor
  · rw [Nat.xor_assoc u 1 (v ^^^ 1), Nat.xor_comm 1 (v ^^^ 1), Nat.xor_assoc v 1 1, Nat.xor_self, Nat.xor_zero]
  · rw [Nat.xor_assoc u 1 ant, Nat.xor_comm 1 ant, ← Nat.xor_assoc u ant 1]
