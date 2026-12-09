-- Prove2me | solution 1 for CartesianWedgeSNF.mem_dvd_listProd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:22:44.296918+00:00
-- url     : https://prove2.me/submissions/7c3de845-2d9d-4463-b01d-e8e379a892f5

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution : ∀ (ns : List Nat) (x : Nat), x ∈ ns -> x ∣ listProd ns
  | [], _, h => nomatch h
  | y :: ys, x, h => by
      simp only [List.mem_cons] at h
      cases h with
      | inl heq =>
        rw [heq]
        exact ⟨listProd ys, rfl⟩
      | inr htail =>
        exact Nat.dvd_trans (solution ys x htail) (Nat.dvd_mul_left _ _)
