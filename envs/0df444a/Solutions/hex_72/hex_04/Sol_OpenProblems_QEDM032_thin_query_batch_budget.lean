-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_query_batch_budget
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T23:29:51.569307+00:00
-- url     : https://prove2.me/submissions/bc082226-b430-4531-b21f-9e3f21a6dcc0

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

/-!
QED-M032: the real-arithmetic budget comparison for the data-structure-to-batch passage.

The batch program obtained from the online thin-product data structure runs in time
proportional to `N^2 / D^γp + |W| * D^γq + (input length) + |W| + 1`, where the input length is
`3 + 2 N D + 2 |W|`.  With `D ≤ N^ε` (`ε < 1/2`), `|W| ≤ N^2 / sqrt D`, and
`γ = min γp (1/2 - γq)`, all terms are dominated by a constant multiple of `N^2 / D^γ + 1`.
-/

/-- The budget comparison `N^2/D^γp + |W| D^γq + O(N D + |W|) ≤ C (N^2/D^γ + 1)`
for `γ = min γp (1/2 - γq)`. -/
theorem solution
    (ε γp γq : ℝ) (hε : ε < 1 / 2) (hγp : 0 < γp) (hγq : 0 < γq) (hγq' : γq < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D m : ℕ), 1 ≤ D → (D : ℝ) ≤ (N : ℝ) ^ ε →
      (m : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt D →
      ((N : ℝ) ^ 2 / (D : ℝ) ^ γp + (m : ℝ) * (D : ℝ) ^ γq
        + ((3 + 2 * N * D + 2 * m : ℕ) : ℝ) + (m : ℝ) + 1) ≤
        C * ((N : ℝ) ^ 2 / (D : ℝ) ^ (min γp (1 / 2 - γq)) + 1) := by

  refine ⟨7, by norm_num, ?_⟩
  intro N D m hD1 hDle hm
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hDnn : (0 : ℝ) ≤ (D : ℝ) := le_of_lt hDpos
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  set γ : ℝ := min γp (1 / 2 - γq) with hγdef
  have hγpos : 0 < γ := lt_min hγp (by linarith)
  have hγnn : 0 ≤ γ := le_of_lt hγpos
  have hγ_le_p : γ ≤ γp := min_le_left _ _
  have hγ_le_q : γ ≤ 1 / 2 - γq := min_le_right _ _
  have hγ_lt_half : γ < 1 / 2 := by linarith
  have hDγ_pos : 0 < (D : ℝ) ^ γ := Real.rpow_pos_of_pos hDpos γ
  have hDγp_pos : 0 < (D : ℝ) ^ γp := Real.rpow_pos_of_pos hDpos γp
  have hDγq_pos : 0 < (D : ℝ) ^ γq := Real.rpow_pos_of_pos hDpos γq
  have hDγ_le_p : (D : ℝ) ^ γ ≤ (D : ℝ) ^ γp :=
    Real.rpow_le_rpow_of_exponent_le hDge1 hγ_le_p
  have hDγ_le_q : (D : ℝ) ^ γ ≤ (D : ℝ) ^ (1 / 2 - γq) :=
    Real.rpow_le_rpow_of_exponent_le hDge1 hγ_le_q
  have hN2nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  set T : ℝ := (N : ℝ) ^ 2 / (D : ℝ) ^ γ with hTdef
  have hTnn : 0 ≤ T := by positivity
  -- Term 1
  have h1 : (N : ℝ) ^ 2 / (D : ℝ) ^ γp ≤ T := by
    rw [hTdef]
    exact div_le_div_of_nonneg_left hN2nn hDγ_pos hDγ_le_p
  -- Term 2
  have hsqrt : Real.sqrt (D : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hm' : (m : ℝ) ≤ (N : ℝ) ^ 2 / (D : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← hsqrt]; exact hm
  have h2a : (m : ℝ) * (D : ℝ) ^ γq ≤ ((N : ℝ) ^ 2 / (D : ℝ) ^ (1 / 2 : ℝ)) * (D : ℝ) ^ γq :=
    mul_le_mul_of_nonneg_right hm' (Real.rpow_nonneg hDnn γq)
  have h2b : ((N : ℝ) ^ 2 / (D : ℝ) ^ (1 / 2 : ℝ)) * (D : ℝ) ^ γq
      = (N : ℝ) ^ 2 / (D : ℝ) ^ (1 / 2 - γq) := by
    rw [Real.rpow_sub hDpos (1 / 2) γq]
    field_simp
  have h2c : (N : ℝ) ^ 2 / (D : ℝ) ^ (1 / 2 - γq) ≤ T := by
    rw [hTdef]
    exact div_le_div_of_nonneg_left hN2nn hDγ_pos hDγ_le_q
  have h2 : (m : ℝ) * (D : ℝ) ^ γq ≤ T := by
    rw [← h2b] at h2c
    exact h2a.trans h2c
  -- Term 4
  have hmT : (m : ℝ) ≤ T := by
    have hhalf : γ ≤ 1 / 2 := by linarith
    have hle : (D : ℝ) ^ γ ≤ (D : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hDge1 hhalf
    have hpos : 0 < (D : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hDpos _
    have h := div_le_div_of_nonneg_left hN2nn hDγ_pos hle
    rw [hTdef]
    exact hm'.trans h
  -- Term 3: N * D ≤ T
  have hND : (N : ℝ) * (D : ℝ) ≤ T := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      simp [hTdef]
    · have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNposR
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hND1 : (N : ℝ) * (D : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hDle hNnn
      have hND2 : (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hNposR, Real.rpow_one]
      have hεγ : ε * γ ≤ 1 / 4 := by
        rcases le_or_gt 0 ε with hε0 | hε0
        · have h := mul_le_mul hε.le hγ_lt_half.le hγnn (by norm_num : (0:ℝ) ≤ 1/2)
          nlinarith
        · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hε0) hγnn
          nlinarith
      have hexp : 1 + ε ≤ 2 - ε * γ := by nlinarith
      have hND3 : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (2 - ε * γ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hexp
      have hND4 : (N : ℝ) ^ (2 - ε * γ) ≤ T := by
        rw [hTdef]
        have hsplit : (N : ℝ) ^ (2 - ε * γ) = (N : ℝ) ^ 2 / (N : ℝ) ^ (ε * γ) := by
          rw [Real.rpow_sub hNposR, Real.rpow_two]
        rw [hsplit]
        have hmul : (N : ℝ) ^ (ε * γ) = ((N : ℝ) ^ ε) ^ γ := Real.rpow_mul hNnn ε γ
        rw [hmul]
        have hle : (D : ℝ) ^ γ ≤ ((N : ℝ) ^ ε) ^ γ :=
          Real.rpow_le_rpow hDnn hDle hγnn
        exact div_le_div_of_nonneg_left hN2nn hDγ_pos hle
      exact hND1.trans (hND2.trans_le (hND3.trans hND4))
  -- Term 3 bound
  have h3 : ((3 + 2 * N * D + 2 * m : ℕ) : ℝ) ≤ 3 + 4 * T := by
    push_cast
    nlinarith [hND, hmT]
  have htotal : (N : ℝ) ^ 2 / (D : ℝ) ^ γp + (m : ℝ) * (D : ℝ) ^ γq
      + ((3 + 2 * N * D + 2 * m : ℕ) : ℝ) + (m : ℝ) + 1 ≤ 7 * (T + 1) := by
    nlinarith [h1, h2, h3, hmT]
  calc (N : ℝ) ^ 2 / (D : ℝ) ^ γp + (m : ℝ) * (D : ℝ) ^ γq
        + ((3 + 2 * N * D + 2 * m : ℕ) : ℝ) + (m : ℝ) + 1
      ≤ 7 * (T + 1) := htotal
    _ = 7 * ((N : ℝ) ^ 2 / (D : ℝ) ^ (min γp (1 / 2 - γq)) + 1) := by rw [hTdef, hγdef]


