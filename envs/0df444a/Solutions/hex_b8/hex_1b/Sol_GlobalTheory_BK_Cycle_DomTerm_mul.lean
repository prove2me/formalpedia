-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.DomTerm.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:22.387056+00:00
-- url     : https://prove2.me/submissions/3d5f90d5-6698-48fb-98f7-573512f14b8f

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_42.hex_de.Thm_GlobalTheory_BK_Cycle_norm_sum_mul_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
private lemma norm_mul_mul_pow_add_eq_mul_weighted {L : Type} [NormedField L] (ρ : ℝ) (x y : L) (a b : ℕ) :
    ‖x * y‖ * ρ ^ (a + b) = (‖x‖ * ρ ^ a) * (‖y‖ * ρ ^ b) := by
  rw [norm_mul, pow_add]
  ring
private lemma norm_sum_mul_le_of_forall_norm_mul_le {ι : Type} (s : Finset ι) (F : ι → K) {w c : ℝ} (hw : 0 < w)
    (hc : 0 ≤ c) (h : ∀ p ∈ s, ‖F p‖ * w ≤ c) : ‖∑ p ∈ s, F p‖ * w ≤ c := by
  have hb : ‖∑ p ∈ s, F p‖ ≤ c / w :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hc hw.le)
      (fun p hp => (le_div_iff₀ hw).mpr (h p hp))
  exact (le_div_iff₀ hw).mp hb
end GlobalTheory.BK.Cycle
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
namespace DomTerm
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {f g : K⟦X⟧} {i j : ℕ} {c d : ℝ} (h : DomTerm ρ f i c)
    (h' : DomTerm ρ g j d) : DomTerm ρ (f * g) (i + j) (c * d) := by
  obtain ⟨hc, hi, hle, hlt⟩ := h
  obtain ⟨hd, hj, hle', hlt'⟩ := h'
  have hcd : 0 < c * d := mul_pos hc hd
  have hnn : ∀ (x : K) (n : ℕ), 0 ≤ ‖x‖ * ρ ^ n := fun x n => mul_nonneg (norm_nonneg x) (pow_pos hρ n).le
  have term_lt : ∀ a b, (a < i ∨ b < j) → ‖coeff a f * coeff b g‖ * ρ ^ (a + b) < c * d := by
    intro a b hab
    rw [norm_mul_mul_pow_add_eq_mul_weighted]
    rcases hab with ha | hb
    · calc ‖coeff a f‖ * ρ ^ a * (‖coeff b g‖ * ρ ^ b)
          ≤ ‖coeff a f‖ * ρ ^ a * d := mul_le_mul_of_nonneg_left (hle' b) (hnn _ a)
        _ < c * d := mul_lt_mul_of_pos_right (hlt a ha) hd
    · calc ‖coeff a f‖ * ρ ^ a * (‖coeff b g‖ * ρ ^ b)
          ≤ c * (‖coeff b g‖ * ρ ^ b) := mul_le_mul_of_nonneg_right (hle a) (hnn _ b)
        _ < c * d := mul_lt_mul_of_pos_left (hlt' b hb) hc
  have sum_lt : ∀ (n : ℕ) (s : Finset (ℕ × ℕ)), (∀ p ∈ s, p.1 + p.2 = n ∧ (p.1 < i ∨ p.2 < j)) →
      ‖∑ p ∈ s, coeff p.1 f * coeff p.2 g‖ * ρ ^ n < c * d := by
    intro n s hs
    refine norm_sum_mul_lt s (fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g) (pow_pos hρ n).le hcd fun p hp => ?_
    obtain ⟨h1, h2⟩ := hs p hp
    rw [← h1]
    exact term_lt p.1 p.2 h2
  refine ⟨hcd, ?_, fun n => ?_, fun n hn => ?_⟩
  · have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : ‖coeff i f * coeff j g‖ * ρ ^ (i + j) = c * d := by
      rw [norm_mul_mul_pow_add_eq_mul_weighted, hi, hj]
    have hrest := sum_lt (i + j) ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)) (by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hp
      show a + b = i + j ∧ (a < i ∨ b < j)
      omega)
    have hlt2 : ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), coeff p.1 f * coeff p.2 g‖ <
        ‖coeff i f * coeff j g‖ :=
      lt_of_mul_lt_mul_right (by rw [hmain]; exact hrest) (pow_pos hρ (i + j)).le
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt2.ne', max_eq_left hlt2.le, hmain]
  · rw [coeff_mul]
    refine norm_sum_mul_le_of_forall_norm_mul_le _ (fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g) (pow_pos hρ n) hcd.le
      fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, norm_mul_mul_pow_add_eq_mul_weighted]
    exact mul_le_mul (hle p.1) (hle' p.2) (hnn _ _) hc.le
  · rw [coeff_mul]
    apply sum_lt
    rintro ⟨a, b⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    show a + b = n ∧ (a < i ∨ b < j)
    omega
end DomTerm
end GlobalTheory.BK.Cycle
