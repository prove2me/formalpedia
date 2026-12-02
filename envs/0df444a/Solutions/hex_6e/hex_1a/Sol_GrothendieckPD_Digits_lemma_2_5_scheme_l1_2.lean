-- Prove2me | solution 2 for GrothendieckPD.Digits.lemma_2_5_scheme_l1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:53:09.767618+00:00
-- url     : https://prove2.me/submissions/31531e8e-14ab-4b2b-8964-9a5d7843a783

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames
import Theorems.hex_0e.hex_40.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_l1
import Theorems.hex_1a.hex_29.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_integrable

open MeasureTheory Filter GrothendieckPD.Digits
open scoped BigOperators

theorem solution :
    ∀ (n : ℕ) (S : GrothendieckLB.MixedScheme n),
      (Summable fun m => |schemeCoeff S m|) ∧ (∑' m, |schemeCoeff S m| ≤ 1) := by
  intro n S
  let _ : MeasurableSpace S.Ω := S.mΩ
  let _ : IsProbabilityMeasure S.μ := S.prob
  have hbound : ∀ s : Finset ℕ, ∑ m ∈ s, |schemeCoeff S m| ≤ 1 := by
    intro s
    have hint : ∀ m ∈ s, Integrable (fun ω => |coeff m (S.F ω) (S.G ω)|) S.μ :=
      fun m _ => (GrothendieckPD.Digits.lemma_2_5_coeff_integrable n m S).abs
    calc
      ∑ m ∈ s, |schemeCoeff S m|
          = ∑ m ∈ s, ‖∫ ω, coeff m (S.F ω) (S.G ω) ∂S.μ‖ := by
            refine Finset.sum_congr rfl fun m _ => (Real.norm_eq_abs _).symm
      _ ≤ ∑ m ∈ s, ∫ ω, |coeff m (S.F ω) (S.G ω)| ∂S.μ := by
            refine Finset.sum_le_sum fun m _ => ?_
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => coeff m (S.F ω) (S.G ω))
      _ = ∫ ω, (∑ m ∈ s, |coeff m (S.F ω) (S.G ω)|) ∂S.μ :=
            (integral_finsetSum s hint).symm
      _ ≤ ∫ _ω, (1 : ℝ) ∂S.μ := by
            refine integral_mono (integrable_finsetSum s hint) (integrable_const (1 : ℝ)) fun ω => ?_
            have h := GrothendieckPD.Digits.lemma_2_5_coeff_l1 n (S.F ω) (S.G ω) (S.sign_F ω) (S.sign_G ω)
            exact (h.1.sum_le_tsum s (fun m _ => abs_nonneg _)).trans h.2
      _ = 1 := by simp
  have hsum : Summable (fun m => |schemeCoeff S m|) :=
    summable_of_sum_le (fun m => abs_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
