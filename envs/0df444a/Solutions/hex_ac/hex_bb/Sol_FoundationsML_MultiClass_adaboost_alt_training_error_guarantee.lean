-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_alt_training_error_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:57:46.429595+00:00
-- url     : https://prove2.me/submissions/a7854f2d-c943-4ee6-8ddc-e61f223eea90

import Mathlib
import Theorems.hex_b7.hex_ab.Thm_FoundationsML_MultiClass_adaboost_alt_coordinate_step_guarantee
import Theorems.hex_ef.hex_1f.Thm_FoundationsML_MultiClass_adaboost_alt_objective_props

open FoundationsML.MultiClass

theorem solution {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, -1 ≤ h j z ∧ h j z ≤ 1) (T : ℕ) (jsel : ℕ → Fin N) (α : ℕ → Fin N → ℝ) :
    let G : (Fin N → ℝ) → ℝ := fun a => ∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)))
    let r : (Fin N → ℝ) → Fin N → ℝ := fun a j0 => (∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))) *
        ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / G a
    α 0 = 0 →
    (∀ t < T, -1 < r (α t) (jsel t) ∧ r (α t) (jsel t) < 1) →
    (∀ t < T, α (t + 1) = α t + ((1 / 2) * Real.log ((1 + r (α t) (jsel t)) /
      (1 - r (α t) (jsel t)))) • (Pi.single (jsel t) (1 : ℝ) : Fin N → ℝ)) →
    G (α T) ≤ m * ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ∧
      (1 / (m : ℝ)) * (∑ i, (if ∑ l, (if y i l then (1 : ℝ) else -1) *
          ∑ j, α T j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
        ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ∧
      ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ≤
        Real.exp (-(∑ t ∈ Finset.range T, r (α t) (jsel t) ^ 2) / 2) := by
  intro G r h0 hr hstep
  -- step bound
  have step : ∀ t < T, G (α (t + 1)) ≤ Real.sqrt (1 - r (α t) (jsel t) ^ 2) * G (α t) := by
    intro t ht
    have := adaboost_alt_coordinate_step_guarantee k m N hk hm S y h hh (α t) (jsel t) (hr t ht)
    rw [hstep t ht]
    simpa [G, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have hG0 : G 0 = m := by simp [G]
  have hiter : ∀ n ≤ T, G (α n) ≤ m * ∏ t ∈ Finset.range n, Real.sqrt (1 - r (α t) (jsel t) ^ 2) := by
    intro n
    induction n with
    | zero => intro _; rw [h0, hG0]; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := step n (by omega)
      rw [Finset.prod_range_succ]
      have hs : 0 ≤ Real.sqrt (1 - r (α n) (jsel n) ^ 2) := Real.sqrt_nonneg _
      calc G (α (n + 1)) ≤ Real.sqrt (1 - r (α n) (jsel n) ^ 2) * G (α n) := h2
        _ ≤ Real.sqrt (1 - r (α n) (jsel n) ^ 2) *
            (m * ∏ t ∈ Finset.range n, Real.sqrt (1 - r (α t) (jsel t) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hs
        _ = _ := by ring
  have hA := hiter T le_rfl
  refine ⟨hA, ?_, ?_⟩
  · have herr := (adaboost_alt_objective_props k m N hk S y h).2.2 (α T)
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm
    have : (∑ i, (if ∑ l, (if y i l then (1 : ℝ) else -1) *
          ∑ j, α T j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
        m * ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) :=
      le_trans herr hA
    rw [one_div, inv_mul_le_iff₀ hmpos]
    exact this
  · -- product of sqrt(1 - r^2) ≤ exp(-Σ r^2 / 2)
    have hfac : ∀ x : ℝ, Real.sqrt (1 - x ^ 2) ≤ Real.exp (-(x ^ 2) / 2) := by
      intro x
      rw [Real.sqrt_le_left (Real.exp_pos _).le]
      rw [← Real.exp_nat_mul]
      push_cast
      have := Real.add_one_le_exp (-(x ^ 2))
      have e : (2:ℝ) * (-(x ^ 2) / 2) = -(x ^ 2) := by ring
      rw [e]; linarith
    calc ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2)
        ≤ ∏ t ∈ Finset.range T, Real.exp (-(r (α t) (jsel t) ^ 2) / 2) := by
          apply Finset.prod_le_prod
          · intro t _; exact Real.sqrt_nonneg _
          · intro t _; exact hfac _
      _ = Real.exp (-(∑ t ∈ Finset.range T, r (α t) (jsel t) ^ 2) / 2) := by
          rw [← Real.exp_sum]; congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
