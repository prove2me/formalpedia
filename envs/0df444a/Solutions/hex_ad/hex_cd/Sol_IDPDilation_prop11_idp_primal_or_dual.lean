-- Prove2me | solution 1 for IDPDilation.prop11_idp_primal_or_dual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:05:02.075477+00:00
-- url     : https://prove2.me/submissions/bda4fbc2-8fd0-4d09-8452-638d712b720b

import Theorems.hex_ab.hex_00.Thm_IDPDilation_corollary_13
import Theorems.hex_6d.hex_de.Thm_IDPDilation_corollary_15
import Theorems.hex_d3.hex_05.Thm_IDPDilation_idp_union

open FourBlockIP.FPT in
theorem solution (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (IDPDilation.DualTDLe S.2.2 d Finset.univ ∨
        IDPDilation.DualTDLe S.2.2.transpose d Finset.univ)} M := by
  obtain ⟨M1, h1, hidp1⟩ := IDPDilation.corollary_13 d Δ
  obtain ⟨M2, h2, hidp2⟩ := IDPDilation.corollary_15 d Δ
  refine ⟨M1 * M2, Nat.mul_pos h1 h2, ?_⟩
  have h := IDPDilation.idp_union _ _ M1 M2 h1 h2 hidp1 hidp2
  have hset : {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (IDPDilation.DualTDLe S.2.2 d Finset.univ ∨
        IDPDilation.DualTDLe S.2.2.transpose d Finset.univ)} =
      {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
        IDPDilation.DualTDLe S.2.2 d Finset.univ} ∪
      {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
        IDPDilation.DualTDLe S.2.2.transpose d Finset.univ} := by
    ext S
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hset]
  exact h
