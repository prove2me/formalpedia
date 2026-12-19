-- Prove2me | solution 1 for MixedPB.mes_outcomes_invariant_under_scaling_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:37:39.215915+00:00
-- url     : https://prove2.me/submissions/a96f5cd0-cdd9-4663-9b89-c02a72849100

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MESScale

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma rate_iff (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (s : MESState n P)
    (p : P) (ρ : ℝ) :
    MESRate I (fun q => t * μ q) s p ρ ↔ MESRate I μ s p (ρ * t) := by
  unfold MESRate
  have h : ∀ i, min (s.remaining i) (ρ * (t * μ p)) = min (s.remaining i) (ρ * t * μ p) := by
    intro i; rw [mul_assoc]
  simp only [h]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨mul_nonneg h0 ht.le, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨nonneg_of_mul_nonneg_left h0 ht, h1⟩

lemma least_iff (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (s : MESState n P)
    (p : P) (ρ : ℝ) :
    IsLeastMESRate I (fun q => t * μ q) s p ρ ↔ IsLeastMESRate I μ s p (ρ * t) := by
  unfold IsLeastMESRate
  rw [rate_iff I μ t ht]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun q hq => ?_⟩
    have : MESRate I (fun q => t * μ q) s p (q / t) := by
      rw [rate_iff I μ t ht, div_mul_cancel₀ q ht.ne']; exact hq
    have := h1 _ this
    rw [le_div_iff₀ ht] at this
    exact this
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun q hq => ?_⟩
    have := h1 _ ((rate_iff I μ t ht s p q).1 hq)
    exact le_of_mul_le_mul_right this ht

lemma selects_iff (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (s : MESState n P)
    (p : P) (ρ : ℝ) :
    MESSelects I (fun q => t * μ q) s p ρ ↔ MESSelects I μ s p (ρ * t) := by
  unfold MESSelects
  rw [least_iff I μ t ht]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun q σ hq hσ => ?_⟩
    have : IsLeastMESRate I (fun q => t * μ q) s q (σ / t) := by
      rw [least_iff I μ t ht, div_mul_cancel₀ σ ht.ne']; exact hσ
    have := h2 q _ hq this
    rw [le_div_iff₀ ht] at this
    exact this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun q σ hq hσ => ?_⟩
    have := h2 q _ hq ((least_iff I μ t ht s q σ).1 hσ)
    exact le_of_mul_le_mul_right this ht

lemma next_eq (I : Instance n P) (μ : P → ℝ) (t : ℝ) (s : MESState n P) (p : P) (ρ : ℝ) :
    mesNext I (fun q => t * μ q) s p ρ = mesNext I μ s p (ρ * t) := by
  unfold mesNext
  simp only [mul_assoc]

lemma run_scale (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (s u : MESState n P)
    (h : MESRun I (fun q => t * μ q) s u) : MESRun I μ s u := by
  induction h with
  | refl s => exact MESRun.refl s
  | step s v u p ρ hsel hv _ ih =>
      exact MESRun.step s v u p (ρ * t) ((selects_iff I μ t ht s p ρ).1 hsel)
        (by rw [hv, next_eq]) ih

end MESScale

open MESScale in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (P₀ : Finset P) (b : Fin n → ℝ)
    (Pstar : Finset P) :
    IsMESOutcome I (fun q => t * μ q) P₀ b Pstar ↔ IsMESOutcome I μ P₀ b Pstar := by
  unfold IsMESOutcome
  constructor
  · rintro ⟨s, hs, hT, hc⟩
    exact ⟨s, run_scale I μ t ht _ _ hs, hT, hc⟩
  · rintro ⟨s, hs, hT, hc⟩
    refine ⟨s, ?_, hT, hc⟩
    have hμ : μ = fun q => t⁻¹ * (t * μ q) := by
      funext q; field_simp
    rw [hμ] at hs
    exact run_scale I (fun q => t * μ q) t⁻¹ (inv_pos.2 ht) _ _ hs
