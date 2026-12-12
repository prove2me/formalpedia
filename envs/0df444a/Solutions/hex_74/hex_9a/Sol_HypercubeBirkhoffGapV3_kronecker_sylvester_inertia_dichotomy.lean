-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.kronecker_sylvester_inertia_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:36:39.7458+00:00
-- url     : https://prove2.me/submissions/87c0002c-e18b-4500-a150-ea86168ddd7b

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_2d.hex_bd.Thm_HypercubeBirkhoffGapV3_int_pow_neg_sign
import Theorems.hex_b4.hex_04.Thm_HypercubeBirkhoffGapV3_int_pow_pos

open HypercubeBirkhoffGapV3

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) (S L : Nat) :
    let eig := kronEig a b S L
    -- 1. Ferromagnetic (b < a): ALL eigenvalues strictly positive
    (b < a → 0 < eig) ∧
    -- 2. Zero coupling (a = b): rank 1 (strictly positive iff |S| = 0, zero iff |S| >= 1)
    (a = b → (popcount S L = 0 → 0 < eig) ∧ (1 ≤ popcount S L → eig = 0)) ∧
    -- 3. Antiferromagnetic (a < b): positive on even |S|, negative on odd |S|
    (a < b → (popcount S L % 2 = 0 → 0 < eig) ∧ (popcount S L % 2 = 1 → eig < 0)) := by
  intro eig
  have hab_pos : 0 < a + b := by omega
  have hp1 : 0 < (a + b) ^ (L - popcount S L) := int_pow_pos (a + b) hab_pos _
  refine ⟨?_, ?_, ?_⟩
  · intro hba
    exact Int.mul_pos hp1 (int_pow_pos (a - b) (by omega) _)
  · intro heq
    subst heq
    have h0 : a - a = 0 := by omega
    constructor
    · intro hp0; unfold eig kronEig; rw [hp0] at hp1 ⊢; rw [Int.pow_zero]; omega
    · intro hp1'
      unfold eig kronEig
      have hsucc : popcount S L = (popcount S L - 1) + 1 := by omega
      rw [hsucc, Int.pow_succ, h0]; grind
  · intro hab
    have ⟨hev, hodd⟩ := int_pow_neg_sign (a - b) (by omega) (popcount S L)
    constructor
    · intro h; exact Int.mul_pos hp1 (hev h)
    · intro h
      have hn := hodd h
      have hp := Int.mul_pos hp1 (by omega : 0 < -((a - b) ^ popcount S L))
      have heq : (a + b) ^ (L - popcount S L) * (-((a - b) ^ popcount S L)) = -eig := by
        unfold eig kronEig; grind
      omega
