-- Prove2me | solution 1 for ShapleyFair.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:00:13.958737+00:00
-- url     : https://prove2.me/submissions/c88c2df4-68e3-4a91-89f7-5744d78c650b

import Theorems.hex_76.hex_23.Thm_ShapleyFair_lemma_3_7
import Theorems.hex_e7.hex_8b.Thm_ShapleyFair_lemma_A_3

open ShapleyFair

theorem solution :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
      (samplingAlgorithmCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ x ell,
      IsCPOptimal I (sampleEstimate I ω) x ell →
      Feasible x ∧ IsSVF I ((1 + ε) * optimalRatio I) x} ≥
      1 - δ := by
  obtain ⟨c,d,hcost⟩ := lemma_3_7.1
  refine ⟨⟨c+1,d,?_⟩, fun hn I hI ε δ he hd => lemma_A_3 hn I hI ε δ he hd⟩
  intro n m ε δ hn he hd
  let B := (n : ℝ) + m + 1/ε + Real.log (1/δ) + 1
  have hp := he.1
  have hl := Real.log_nonneg ((le_div_iff₀ hd.1).mpr (by linarith [hd.2] : 1*δ ≤ (1:ℝ)))
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hpow := one_le_pow₀ hb (n := d)
  unfold samplingAlgorithmCost
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (hcost n m ε δ hn he hd) hpow
