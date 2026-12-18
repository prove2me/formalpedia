-- Prove2me | solution 1 for CarbonPricingTraffic.definition_3_1_poa_le_smoothness_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:30:36.685657+00:00
-- url     : https://prove2.me/submissions/9682667a-4baf-4b4f-b776-a73f64ddeaa8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (C : FunctionClass) (N : Inst)
    (τ : N.Flow → N.Flow) (hC : C N τ) (x : N.Flow) (hx : N.IsWardrop τ x) (y : N.Flow)
    (hy : y ∈ N.feasible) (hpos : 0 < totalTravel τ y) :
    ENNReal.ofReal (totalTravel τ x) ≤ smoothnessBound C * ENNReal.ofReal (totalTravel τ y) := by
  set Tx := totalTravel τ x with hTx
  set Ty := totalTravel τ y with hTy
  set c := ENNReal.ofReal Ty with hcdef
  have hc0 : c ≠ 0 := by simp [c, hpos]
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hVI := (lemma_3_1 N τ x hx.1).1 hx y hy
  -- the infimum over smoothness parameters for this `τ`
  have key : ENNReal.ofReal Tx ≤
      (⨅ (α : ℝ) (β : ℝ) (_ : IsSmooth N τ α β), ENNReal.ofReal (α / (1 - β))) * c := by
    rw [← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hcT)]
    refine le_iInf fun α => le_iInf fun β => le_iInf fun hs => ?_
    obtain ⟨hα, hβ0, hβ1, _, hsm⟩ := hs
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hcT), hcdef,
      ← ENNReal.ofReal_mul (div_nonneg hα.le (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hsm x hx.1 y hy
    have h2 : ∑ ip, τ x ip * (y ip - x ip) = ∑ ip, τ x ip * y ip - Tx := by
      simp only [hTx, totalTravel, mul_sub, Finset.sum_sub_distrib]
    have h3 : (1 - β) * Tx ≤ α * Ty := by
      simp only [hTx, hTy, totalTravel] at h1 h2 ⊢
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  refine key.trans ?_
  gcongr
  unfold smoothnessBound
  exact le_iSup_of_le N (le_iSup_of_le τ (le_iSup_of_le hC le_rfl))
