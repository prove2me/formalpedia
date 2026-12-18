-- Prove2me | solution 1 for FullNonlocality.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:02:36.820846+00:00
-- url     : https://prove2.me/submissions/25c48c9a-0134-4de3-9d78-d2aecb3bdb74

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt
import Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas
import Theorems.hex_01.hex_d4.Thm_FullNonlocality_theorem_appE

set_option autoImplicit false

open FullNonlocality

namespace T3Aux

lemma f_nonneg {d : ℕ} (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) (j : Fin d) :
    0 ≤ overlapFun lam (lam j) := by
  unfold overlapFun
  have h1 : 0 ≤ ∑ i, |lam i - lam j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ lam j * Real.sqrt d := mul_nonneg (hlam.1 j) (Real.sqrt_nonneg _)
  linarith

lemma inf_bounds {d : ℕ} (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) :
    0 ≤ (⨅ j, overlapFun lam (lam j)) ∧
      (⨅ j, overlapFun lam (lam j)) ≤ 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam := by
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hlam.2; simp at this
  obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := lam)
  have hmin : lamMin lam = lam j0 := by rw [lamMin, hj0]
  have hle : ∀ i, lam j0 ≤ lam i := fun i => by rw [hj0]; exact ciInf_le (Finite.bddBelow_range _) i
  refine ⟨le_ciInf fun j => f_nonneg lam hlam j, ?_⟩
  have h1 : (⨅ j, overlapFun lam (lam j)) ≤ overlapFun lam (lam j0) :=
    ciInf_le (Finite.bddBelow_range _) j0
  have h2 : overlapFun lam (lam j0) = 1 - ((d : ℝ) - Real.sqrt d) * lam j0 := by
    unfold overlapFun
    have : ∑ i, |lam i - lam j0| = ∑ i, (lam i - lam j0) :=
      Finset.sum_congr rfl fun i _ => abs_of_nonneg (by linarith [hle i])
    rw [this, Finset.sum_sub_distrib, hlam.2]
    simp
    ring
  rw [hmin]; linarith

end T3Aux

open T3Aux in
theorem solution (d n : ℕ) (hn : 2 ≤ n)
    (hMUB : ∃ e : Fin n → Fin d → Fin d → ℂ, IsMUBFamily e)
    (lam : Fin d → ℝ) (hlam : IsSchmidtCoeffs lam) :
    (2 / (n : ℝ) * lamMax lam +
          ((n : ℝ) - 2) / n * (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ^ 2 ≤
        ((n : ℝ) - 2) / (2 * n - 2) →
      IsFullyNonlocalState (pureState (schmidtVec lam))) ∧
    (max (Real.sqrt (lamMax lam)) (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ≤
        Real.sqrt (((n : ℝ) - 2) / (2 * n - 2)) →
      IsFullyNonlocalState (pureState (schmidtVec lam))) := by
  obtain ⟨hf0, hf1⟩ := inf_bounds lam hlam
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ ((n : ℝ) - 2) / n := div_nonneg (by linarith) (by linarith)
  have hsq : (⨅ j, overlapFun lam (lam j)) ^ 2 ≤
      (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ^ 2 := pow_le_pow_left₀ hf0 hf1 2
  have part1 : 2 / (n : ℝ) * lamMax lam +
        ((n : ℝ) - 2) / n * (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ^ 2 ≤
      ((n : ℝ) - 2) / (2 * n - 2) → IsFullyNonlocalState (pureState (schmidtVec lam)) := by
    intro h
    apply FullNonlocality.theorem_appE d n hn hMUB lam hlam
    have := mul_le_mul_of_nonneg_left hsq hc0
    linarith
  refine ⟨part1, fun h => part1 ?_⟩
  have hq0 : 0 ≤ ((n : ℝ) - 2) / (2 * n - 2) := div_nonneg (by linarith) (by linarith)
  have hd : Nonempty (Fin d) := by
    by_contra h'
    rw [not_nonempty_iff] at h'
    have := hlam.2; simp at this
  have hL0 : 0 ≤ lamMax lam := by
    obtain ⟨i⟩ := hd
    exact le_trans (hlam.1 i) (le_ciSup (Finite.bddAbove_range lam) i)
  have h1 : Real.sqrt (lamMax lam) ≤ Real.sqrt (((n : ℝ) - 2) / (2 * n - 2)) :=
    le_trans (le_max_left _ _) h
  have h2 : 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam ≤ Real.sqrt (((n : ℝ) - 2) / (2 * n - 2)) :=
    le_trans (le_max_right _ _) h
  have hL : lamMax lam ≤ ((n : ℝ) - 2) / (2 * n - 2) := by
    have := (Real.sqrt_le_sqrt_iff hq0).mp h1
    exact this
  have hB0 : 0 ≤ 1 - ((d : ℝ) - Real.sqrt d) * lamMin lam := le_trans hf0 hf1
  have hB : (1 - ((d : ℝ) - Real.sqrt d) * lamMin lam) ^ 2 ≤ ((n : ℝ) - 2) / (2 * n - 2) := by
    have := pow_le_pow_left₀ hB0 h2 2
    rwa [Real.sq_sqrt hq0] at this
  have hsum : 2 / (n : ℝ) + ((n : ℝ) - 2) / n = 1 := by field_simp; ring
  have e1 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 / n)
  have e2 := mul_le_mul_of_nonneg_left hB hc0
  nlinarith
