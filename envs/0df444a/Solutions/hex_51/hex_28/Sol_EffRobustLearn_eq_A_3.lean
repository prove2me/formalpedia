-- Prove2me | solution 1 for EffRobustLearn.eq_A_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:53:30.206411+00:00
-- url     : https://prove2.me/submissions/f8985235-8f84-43fc-872e-6a65627f6960

import Mathlib
import Definitions.hex_c3.hex_63.Def_EffRobustLearn_certificate
import Definitions.hex_b5.hex_ae.Def_EffRobustLearn_certificateProb

open EffRobustLearn

namespace EffRobustLearnAux

theorem in_term (cb yb : Bool) (u : ℝ) :
    radPmf ((pm cb * u - 1) / (1 + |u|)) true * (if cb ≠ yb ∨ true = true then (1 : ℝ) else 0) +
      radPmf ((pm cb * u - 1) / (1 + |u|)) false *
        (if cb ≠ yb ∨ false = true then (1 : ℝ) else 0) =
      (1 + (|u| + pm yb * u - 2 * pm yb * pm cb) / (2 + |u| + pm yb * u)) / 2 := by
  obtain ⟨a, ha, hu⟩ : ∃ a : ℝ, 0 ≤ a ∧ (u = a ∨ u = -a) := by
    rcases le_total 0 u with h | h
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨-u, by linarith, Or.inr (by ring)⟩
  have h1 : (1 + a) ≠ 0 := by positivity
  have h2 : (2 + a + a) ≠ 0 := by positivity
  have h3 : (2 + a + -a) ≠ 0 := by norm_num
  have h4 : (2 + a - a) ≠ 0 := by norm_num
  rcases hu with rfl | rfl
  · rw [abs_of_nonneg ha]
    cases cb <;> cases yb <;> simp [radPmf, pm] <;> field_simp <;> ring
  · rw [abs_neg, abs_of_nonneg ha]
    cases cb <;> cases yb <;> simp [radPmf, pm] <;> field_simp <;> ring

end EffRobustLearnAux

namespace EffRobustLearnAux

theorem key {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A A' : Fin n → ℝ) (B B' : Fin m → ℝ)
    (hA : ∀ i, A i = (1 + A' i) / 2) (hB : ∀ j, B j = (1 + B' j) / 2) :
    (1 / (n : ℝ)) * ∑ i, A i - (1 / (m : ℝ)) * ∑ j, B j =
      (1 / (2 * (n : ℝ))) * ∑ i, A' i - (1 / (2 * (m : ℝ))) * ∑ j, B' j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have e1 : ∑ i, A i = ((n : ℝ) + ∑ i, A' i) / 2 := by
    rw [Finset.sum_congr rfl fun i _ => hA i, ← Finset.sum_div, Finset.sum_add_distrib]
    simp
  have e2 : ∑ j, B j = ((m : ℝ) + ∑ j, B' j) / 2 := by
    rw [Finset.sum_congr rfl fun j _ => hB j, ← Finset.sum_div, Finset.sum_add_distrib]
    simp
  rw [e1, e2]
  field_simp
  ring

end EffRobustLearnAux

theorem solution {X : Type*} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (c : X → Bool) (μ : X → ℝ)
    (hμ : ∀ x, |μ x| ≤ 1) (Sinp : Fin n → X × Bool) (Sref : Fin m → X) :
    certificateProb c μ Sinp Sref = certificate (toPM c) μ Sinp Sref := by
  unfold certificateProb certificate
  refine EffRobustLearnAux.key hn hm _ _ _ _ (fun i => ?_) (fun j => ?_)
  · rw [Fintype.sum_bool]
    convert EffRobustLearnAux.in_term (c (Sinp i).1) (Sinp i).2 (μ (Sinp i).1) using 3 <;> rfl
  · rw [Fintype.sum_bool]
    simp [radPmf, pm, detection]
