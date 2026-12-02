-- Prove2me | solution 1 for BOLDSelect.Balance.bold_window_comparison_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:37.083595+00:00
-- url     : https://prove2.me/submissions/df60ad2c-458e-4224-86c1-de7230623ddd

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_b6.hex_12.Thm_BOLDSelect_Balance_bold_choice_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma w2_argmax_ne {M : ℕ} (θ : Fin M → ℝ) (b : Fin M) (hb : argmaxSet θ = {b}) :
    ∀ x, x ≠ b → θ x ≠ θ b := by
  intro x hx he
  have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
  have hxm : x ∈ argmaxSet θ := by
    unfold argmaxSet at hbm ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
    intro z; rw [he]; exact hbm z
  rw [hb, Finset.mem_singleton] at hxm
  exact hx hxm

/-- The argmin comparison (13) at a non-leader choice `c` of normal BOLD. -/
lemma w2_argmin {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) (hc : BOLDChoice Fam N θ c) (hcb : c ≠ b)
    (x : Fin M) (hx : x ≠ b) :
    (θ c - θ b) ^ 2 / ((s b : ℝ) / N b + (s c : ℝ) / N c) ≤
      (θ x - θ b) ^ 2 / ((s b : ℝ) / N b + (s x : ℝ) / N x) := by
  have h := (bold_choice_gaussian Fam s hs hFam N θ hN b hb c).1 hc
  by_cases hcond : (N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x
  · exact absurd (h.1 hcond) hcb
  · exact (h.2 hcond).2 x hx

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b y z : Fin M) (hyb : y ≠ b) (hzb : z ≠ b) (t0 t1 : ℕ)
    (hb0 : argmaxSet (sampleMean θ0 w xs t0) = {b})
    (hb1 : argmaxSet (sampleMean θ0 w xs t1) = {b})
    (hN0 : ∀ x, 0 < sampleCount xs t0 x) (hN1 : ∀ x, 0 < sampleCount xs t1 x)
    (hz0 : xs t0 = z) (hy1 : xs t1 = y) :
    (s y : ℝ) / sampleCount xs t0 y - (s y : ℝ) / sampleCount xs t1 y ≤
      ((sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 - 1) *
        ((s b : ℝ) / sampleCount xs t0 b - (s b : ℝ) / sampleCount xs t1 b) +
      (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 *
        ((s z : ℝ) / sampleCount xs t0 z - (s z : ℝ) / sampleCount xs t1 z) +
      ((sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 -
        (sampleMean θ0 w xs t1 y - sampleMean θ0 w xs t1 b) ^ 2 /
          (sampleMean θ0 w xs t1 z - sampleMean θ0 w xs t1 b) ^ 2) *
        ((s b : ℝ) / sampleCount xs t1 b + (s z : ℝ) / sampleCount xs t1 z) := by
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  have h0 := w2_argmin Fam s hs hFam _ _ hN0 b hb0 z (hz0 ▸ hX t0) hzb y hyb
  have h1 := w2_argmin Fam s hs hFam _ _ hN1 b hb1 y (hy1 ▸ hX t1) hyb z hzb
  set θ := sampleMean θ0 w xs t0
  set θ' := sampleMean θ0 w xs t1
  set N := sampleCount xs t0
  set N' := sampleCount xs t1
  have hDz : (θ z - θ b) ^ 2 > 0 := by
    have := w2_argmax_ne θ b hb0 z hzb
    have : θ z - θ b ≠ 0 := sub_ne_zero.2 this
    positivity
  have hDz' : (θ' z - θ' b) ^ 2 > 0 := by
    have := w2_argmax_ne θ' b hb1 z hzb
    have : θ' z - θ' b ≠ 0 := sub_ne_zero.2 this
    positivity
  set Dy := (θ y - θ b) ^ 2
  set Dz := (θ z - θ b) ^ 2
  set Dy' := (θ' y - θ' b) ^ 2
  set Dz' := (θ' z - θ' b) ^ 2
  have hNp : ∀ x, (0 : ℝ) < N x := fun x => by exact_mod_cast hN0 x
  have hNp' : ∀ x, (0 : ℝ) < N' x := fun x => by exact_mod_cast hN1 x
  set Ay := (s b : ℝ) / N b + (s y : ℝ) / N y
  set Az := (s b : ℝ) / N b + (s z : ℝ) / N z
  set Ay' := (s b : ℝ) / N' b + (s y : ℝ) / N' y
  set Az' := (s b : ℝ) / N' b + (s z : ℝ) / N' z
  have hAy : 0 < Ay := by have := hsp b; have := hsp y; have := hNp b; have := hNp y; positivity
  have hAz : 0 < Az := by have := hsp b; have := hsp z; have := hNp b; have := hNp z; positivity
  have hAy' : 0 < Ay' := by have := hsp b; have := hsp y; have := hNp' b; have := hNp' y; positivity
  have hAz' : 0 < Az' := by have := hsp b; have := hsp z; have := hNp' b; have := hNp' z; positivity
  -- (13) at t0 : Dz/Az ≤ Dy/Ay ⇒ Ay ≤ ρ Az
  have k0 : Ay ≤ Dy / Dz * Az := by
    rw [div_le_div_iff₀ hAz hAy] at h0
    rw [div_mul_eq_mul_div, le_div_iff₀ hDz]
    linarith
  -- (13) at t1 : Dy'/Ay' ≤ Dz'/Az' ⇒ ρ' Az' ≤ Ay'
  have k1 : Dy' / Dz' * Az' ≤ Ay' := by
    rw [div_le_div_iff₀ hAy' hAz'] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hDz']
    linarith
  have e : Ay - Ay' = ((s b : ℝ) / N b - (s b : ℝ) / N' b) + ((s y : ℝ) / N y - (s y : ℝ) / N' y) := by
    simp only [Ay, Ay']; ring
  have e2 : Dy / Dz * Az - Dy' / Dz' * Az' = (Dy / Dz - 1) * ((s b : ℝ) / N b - (s b : ℝ) / N' b) +
      Dy / Dz * ((s z : ℝ) / N z - (s z : ℝ) / N' z) + (Dy / Dz - Dy' / Dz') * Az' +
      ((s b : ℝ) / N b - (s b : ℝ) / N' b) := by
    simp only [Az, Az']; ring
  linarith


