-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.gamma_mem_GammaIC
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:51:05.474918+00:00
-- url     : https://prove2.me/submissions/b4ba4a44-09df-4c93-b148-e067ca98d4e4

import Theorems.hex_cf.hex_eb.Thm_DoubleMoralHazard_Baseline_tenureContract_limitedLiability
import Theorems.hex_26.hex_46.Thm_DoubleMoralHazard_Baseline_tenureContract_measurable
import Theorems.hex_59.hex_0d.Thm_DoubleMoralHazard_Baseline_tenureContract_IC
import Theorems.hex_93.hex_c3.Thm_DoubleMoralHazard_Baseline_proposition_1
import Theorems.hex_36.hex_34.Thm_DoubleMoralHazard_Baseline_lemma_4_case1
import Theorems.hex_8e.hex_8e.Thm_DoubleMoralHazard_Baseline_lemma_4_case2
import Theorems.hex_b2.hex_1b.Thm_DoubleMoralHazard_Baseline_lemma_4_case3

open DoubleMoralHazard.Baseline Set in
theorem solution (P : Params) :
    (P.c ≤ P.mu * P.p * P.Ru → ∀ w ∈ Icc 0 P.wbar1, gamma1 P w ∈ GammaIC P) ∧
    (P.mu * P.p * P.Ru < P.c ∧ P.c < P.mu * P.Ru → ∀ w ∈ Icc 0 P.wbar2, gamma2 P w ∈ GammaIC P) ∧
    (P.mu * P.Ru ≤ P.c → ∀ w ∈ Icc 0 P.wbar3, gamma3 P w ∈ GammaIC P) := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hR := P.Ru_pos
  have hc := P.c_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hcase w hw
    obtain ⟨G, hG, -⟩ := lemma_4_case1 P hcase
    have hu := ((proposition_1 P).1 hcase G hG w hw).2
    have hj : P.p * P.Ru + (1 - P.p) * 0 = P.p * P.Ru := by ring
    refine ⟨⟨tenureContract_limitedLiability P _ _ _ w, tenureContract_measurable P _ _ _ w⟩,
      tenureContract_IC P _ _ _ w hw.1 hw.2 le_rfl le_rfl ?_ ?_, ?_⟩
    · rw [hj]; unfold Params.wbar1; field_simp
    · rw [hj]; linarith
    · rw [hu]; exact ENNReal.ofReal_lt_top
  · intro hcase w hw
    obtain ⟨G, hG, -⟩ := lemma_4_case2 P hcase
    have hu := ((proposition_1 P).2.1 hcase G hG w hw).2
    have hj : P.p * P.Ru + (1 - P.p) * P.betaO = P.c / P.mu := by
      unfold Params.betaO Params.beta
      have : (1 - P.p) ≠ 0 := by linarith
      field_simp
      ring
    have hbo : 0 ≤ P.betaO := by
      unfold Params.betaO Params.beta
      apply div_nonneg _ (by linarith)
      rw [sub_nonneg, le_div_iff₀ hmu]; nlinarith [hcase.1]
    refine ⟨⟨tenureContract_limitedLiability P _ _ _ w, tenureContract_measurable P _ _ _ w⟩,
      tenureContract_IC P _ _ _ w hw.1 hw.2 le_rfl hbo ?_ ?_, ?_⟩
    · rw [hj]; unfold Params.wbar2; field_simp
    · rw [hj]; field_simp; exact le_rfl
    · rw [hu]; exact ENNReal.ofReal_lt_top
  · intro hcase w hw
    obtain ⟨G, hG, -⟩ := lemma_4_case3 P hcase
    have hu := ((proposition_1 P).2.2 hcase G hG w hw).2
    have hj : P.p * P.beta + (1 - P.p) * P.beta = P.c / P.mu := by
      unfold Params.beta; ring
    have hb : P.Ru ≤ P.beta := by
      unfold Params.beta; rw [le_div_iff₀ hmu]; linarith
    refine ⟨⟨tenureContract_limitedLiability P _ _ _ w, tenureContract_measurable P _ _ _ w⟩,
      tenureContract_IC P _ _ _ w hw.1 hw.2 hb (hR.le.trans hb) ?_ ?_, ?_⟩
    · rw [hj]; unfold Params.wbar3 Params.wbar2; field_simp
    · rw [hj]; field_simp; exact le_rfl
    · rw [hu]; exact ENNReal.ofReal_lt_top
