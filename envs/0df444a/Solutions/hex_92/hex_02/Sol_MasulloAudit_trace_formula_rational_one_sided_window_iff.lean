-- Prove2me | solution 1 for MasulloAudit.trace_formula_rational_one_sided_window_iff
-- status  : ACCEPTED   (prove)
-- author  : @deleted
-- created : 2026-11-21T00:56:14.144089+00:00
-- url     : https://prove2.me/submissions/0b28507f-d7c5-470e-8efb-5d313510622f

import Theorems.hex_dc.hex_c3.Thm_MasulloRH_trace_formula_rational_full_strip
import Theorems.hex_6e.hex_d8.Thm_MasulloRH_regularized_mellin_limit
import Theorems.hex_0d.hex_dc.Thm_MasulloRH_weighted_zero_summability
import Theorems.hex_a3.hex_b0.Thm_MasulloRH_regularized_spectral_domination_any_window
import Theorems.hex_46.hex_b5.Thm_MasulloRH_regularized_test_admissible
import Theorems.hex_0a.hex_35.Thm_MasulloRH_single_resolvent_test
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

open MeasureTheory Set Filter MasulloRH
open scoped Topology

/-- The regularized cutoff spectral sums converge to the resolvent sum
(dominated convergence, as in `Alpha0_Sol`). -/
private theorem os_spectralLimit (α : ℝ) (hα : 0 < α)
    (s : ℂ) (hs : (3 / 2 : ℝ) < s.re) :
    Tendsto (fun n : ℕ => cutoffSpectral α n s) atTop
      (𝓝 (regularizedSpectral α s)) := by
  obtain ⟨C, hC, hbound⟩ := regularized_spectral_domination_any_window α s hs
  apply tendsto_tsum_of_dominated_convergence
    ((weighted_zero_summability α hα).mul_left C)
  · intro ρ
    have hr : (ρ : ℂ).re < 1 := ρ.property.2.2.1
    have hwr : ((ρ : ℂ) - 1 / 2).re = (ρ : ℂ).re - 1 / 2 := by simp
    have hm := regularized_mellin_limit s ((ρ : ℂ) - 1 / 2)
      (by rw [hwr]; linarith) (by rw [hwr]; linarith)
    convert hm.const_mul (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) using 1 <;>
      simp only [zetaTraceTerm, zeroResolventTerm] <;> congr 3 <;> ring
  · exact .of_forall hbound

/-- When every zero of the full strip lies in the window, the window is the full strip. -/
private def os_equiv (α : ℝ)
    (h : ∀ ρ : ZetaZerosInTraceStrip (1 / 2), |(ρ : ℂ).re - 1 / 2| < α) :
    ZetaZerosInTraceStrip α ≃ ZetaZerosInTraceStrip (1 / 2) where
  toFun ρ := ⟨ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2.1,
    abs_sub_lt_iff.2 ⟨by linarith [ρ.2.2.2.1], by linarith [ρ.2.2.1]⟩⟩
  invFun ρ := ⟨ρ.1, ρ.2.1, ρ.2.2.1, ρ.2.2.2.1, h ρ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regularized tests are one-sided: they vanish below `exp (1/(n+1)) > 1`. -/
private theorem os_tsupport (n : ℕ) (s : ℂ) :
    tsupport (regularizedTraceTest n s) ⊆ Ioi 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hsub : tsupport (regularizedTraceTest n s) ⊆ Ici (Real.exp (1 / ((n : ℝ) + 1))) := by
    apply closure_minimal _ isClosed_Ici
    intro t ht
    by_contra hlt
    simp only [mem_Ici, not_le] at hlt
    apply ht
    unfold regularizedTraceTest
    split_ifs with h1
    · have hlog : Real.log t < 1 / ((n : ℝ) + 1) := by
        rw [Real.log_lt_iff_lt_exp (by linarith)]; exact hlt
      have hle : ((n : ℝ) + 1) * Real.log t - 1 ≤ 0 := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have := (lt_div_iff₀' hn).1 hlog
        linarith
      simp [traceLogCutoff, h1, Real.smoothTransition.zero_of_nonpos hle]
    · rfl
  exact fun t ht => lt_of_lt_of_le (Real.one_lt_exp_iff.2 hpos) (hsub ht)

theorem solution (α : ℝ) (hα : 0 < α) :
    (∀ (φ : ℝ → ℂ), IsRationalTraceTest φ → tsupport φ ⊆ Ioi 1 →
      IntegrableOn (realTraceIntegrand φ) (Ioi 1) ∧
      Summable (primePowerTraceTerm φ) ∧
      Summable (zetaTraceTerm φ α) ∧
      (∫ t in Ioi (1 : ℝ), realTraceIntegrand φ t) +
        (∑' i : Nat.Primes × ℕ, primePowerTraceTerm φ i) =
        mellin φ (1 / 2) + mellin φ (-1 / 2) -
          ∑' ρ : ZetaZerosInTraceStrip α, zetaTraceTerm φ α ρ) ↔
    ∀ ρ : ZetaZerosInTraceStrip (1 / 2), |(ρ : ℂ).re - 1 / 2| < α := by
  constructor
  · intro H
    have hsum : ∀ φ : ℝ → ℂ, IsRationalTraceTest φ ∧ tsupport φ ⊆ Ioi 1 →
        (∑' ρ : ZetaZerosInTraceStrip α, zetaTraceTerm φ α ρ) =
          ∑' ρ : ZetaZerosInTraceStrip (1 / 2), zetaTraceTerm φ (1 / 2) ρ := by
      intro φ hφ
      have h0 := (H φ hφ.1 hφ.2).2.2.2
      have h1 := (trace_formula_rational_full_strip φ hφ.1).2.2.2
      have := h1.symm.trans h0
      linear_combination this
    have hcut : ∀ n : ℕ, cutoffSpectral α n 3 = cutoffSpectral (1 / 2) n 3 := fun n =>
      hsum _ ⟨regularized_test_admissible n 3, os_tsupport n 3⟩
    have hlα := os_spectralLimit α hα 3 (by norm_num)
    have hlh := os_spectralLimit (1 / 2) (by norm_num) 3 (by norm_num)
    simp only [hcut] at hlα
    have hspec : regularizedSpectral α 3 = regularizedSpectral (1 / 2) 3 :=
      tendsto_nhds_unique hlα hlh
    have hle : (regularizedTraceRHS (1 / 2) 3).re ≤ (regularizedTraceRHS α 3).re := by
      simp only [regularizedTraceRHS, hspec, le_refl]
    exact (single_resolvent_test α).1 hle
  · intro h φ hφ _
    obtain ⟨hI, hP, hZ, hEq⟩ := trace_formula_rational_full_strip φ hφ
    have hcomp : zetaTraceTerm φ α = zetaTraceTerm φ (1 / 2) ∘ os_equiv α h := rfl
    refine ⟨hI, hP, ?_, ?_⟩
    · rw [hcomp]; exact (os_equiv α h).summable_iff.2 hZ
    · rw [hEq, hcomp]
      congr 1
      exact ((os_equiv α h).tsum_eq (zetaTraceTerm φ (1 / 2))).symm

