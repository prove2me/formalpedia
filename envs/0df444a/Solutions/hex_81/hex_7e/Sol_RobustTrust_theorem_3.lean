-- Prove2me | solution 1 for RobustTrust.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:18:18.189786+00:00
-- url     : https://prove2.me/submissions/7361d8f2-4967-4425-b4e5-8664141e7cfe

import Theorems.hex_6c.hex_44.Thm_RobustTrust_mva_no_value
import Theorems.hex_76.hex_52.Thm_RobustTrust_mva_positive_value
import Theorems.hex_26.hex_46.Thm_RobustTrust_regular_problem_exists
import Theorems.hex_47.hex_71.Thm_RobustTrust_mva_le_half
import Theorems.hex_84.hex_11.Thm_RobustTrust_mva_ge_inv_rank
import Theorems.hex_e1.hex_47.Thm_RobustTrust_mva_le_inv_card
import Theorems.hex_98.hex_3a.Thm_RobustTrust_mva_attains_every_value
open MeasureTheory ProbabilityTheory Set RobustTrust

theorem solution {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ((∃ D : DecisionProblem Ω, D.IsAdmissible ∧ 0 < valueOfAdvice D τ μ₀ α) ↔ mva τ μ₀ < α) ∧
      (∀ D : DecisionProblem Ω, D.IsAdmissible → IsRegular D →
        (0 < valueOfAdvice D τ μ₀ α ↔ mva τ μ₀ < α)) ∧
      (1 / (adviceRank τ : ℝ) ≤ mva τ μ₀ ∧ mva τ μ₀ ≤ 1 / 2 ∧
        1 / (Fintype.card Ω : ℝ) ≤ 1 / (adviceRank τ : ℝ)) ∧
      ((adviserSupport τ).Finite → adviceRank τ = (adviserSupport τ).ncard →
        mva τ μ₀ = 1 / (adviceRank τ : ℝ)) ∧
      ∀ α' ∈ Icc (1 / (Fintype.card Ω : ℝ)) (1 / 2),
        ∃ τ' : Measure (Belief Ω),
          IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = α' := by
  have hne : Nonempty Ω := ⟨Classical.choice (by
    by_contra h
    rw [not_nonempty_iff] at h
    have := μ₀.2.2
    simp at this)⟩
  have hfwd : ∀ D : DecisionProblem Ω, D.IsAdmissible → 0 < valueOfAdvice D τ μ₀ α →
      mva τ μ₀ < α := by
    intro D hD hpos
    by_contra h
    exact absurd (mva_no_value μ₀ τ hτ α hα (not_lt.1 h) D hD) (not_le.2 hpos)
  have hRpos : (0 : ℝ) < adviceRank τ := by exact_mod_cast (by omega : 0 < adviceRank τ)
  have hRle : adviceRank τ ≤ Fintype.card Ω := by
    unfold adviceRank
    calc Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' adviserSupport τ))
        ≤ Module.finrank ℝ (Ω → ℝ) := Submodule.finrank_le _
      _ = Fintype.card Ω := Module.finrank_fintype_fun_eq_card ℝ
  refine ⟨⟨fun ⟨D, hD, hpos⟩ => hfwd D hD hpos, fun hlt => ?_⟩,
    fun D hD hreg => ⟨hfwd D hD, fun hlt => mva_positive_value μ₀ τ hτ α hα hlt D hD hreg⟩,
    ⟨mva_ge_inv_rank μ₀ τ hτ hR, mva_le_half μ₀ τ hτ hR, ?_⟩, ?_,
    mva_attains_every_value μ₀ hτ.2.1⟩
  · obtain ⟨D, hD, hreg⟩ := regular_problem_exists (Ω := Ω)
    exact ⟨D, hD, mva_positive_value μ₀ τ hτ α hα hlt D hD hreg⟩
  · apply one_div_le_one_div_of_le hRpos
    exact_mod_cast hRle
  · intro hfin hcard
    exact le_antisymm (mva_le_inv_card μ₀ τ hτ hfin hcard) (mva_ge_inv_rank μ₀ τ hτ hR)
