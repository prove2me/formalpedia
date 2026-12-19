-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_cordon_pricing_per_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:13:41.723759+00:00
-- url     : https://prove2.me/submissions/86e5ecad-080e-44ad-b343-d95d1052a2d5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E] (enter : Finset E)
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) :
    (∀ (t₁ t₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ t₁ → t₁ < t₂ →
      x₁ ∈ N.WE1 τ (fun ip => ((enter.filter (uses ip)).card : ℝ)) t₁ →
      x₂ ∈ N.WE1 τ (fun ip => ((enter.filter (uses ip)).card : ℝ)) t₂ →
      N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x₂ ≤
        N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x₁ ∧ Φ x₁ ≤ Φ x₂) ∧
    (∀ x ∈ N.feasible,
      N.G1 (fun ip => if (enter.filter (uses ip)).Nonempty then 1 else 0) x ≤
        N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x ∧
      (N.G1 (fun ip => if (enter.filter (uses ip)).Nonempty then 1 else 0) x =
          N.G1 (fun ip => ((enter.filter (uses ip)).card : ℝ)) x ↔
        ∀ ip, 0 < x ip → (enter.filter (uses ip)).card ≤ 1)) := by
  classical
  refine ⟨fun t₁ t₂ x₁ x₂ ht₁ ht hx₁ hx₂ =>
    lemma_4_1 N τ Φ hΦ _ (fun ip => Nat.cast_nonneg _) t₁ t₂ ht₁ ht x₁ x₂ hx₁ hx₂, ?_⟩
  intro x hx
  -- termwise comparison of the two charges
  have hle : ∀ ip : N.Path, (if (enter.filter (uses ip)).Nonempty then (1 : ℝ) else 0) ≤
      ((enter.filter (uses ip)).card : ℝ) := by
    intro ip
    split_ifs with h
    · exact_mod_cast Finset.card_pos.2 h
    · exact Nat.cast_nonneg _
  have heq : ∀ ip : N.Path, (if (enter.filter (uses ip)).Nonempty then (1 : ℝ) else 0) =
      ((enter.filter (uses ip)).card : ℝ) ↔ (enter.filter (uses ip)).card ≤ 1 := by
    intro ip
    split_ifs with h
    · have h1 := Finset.card_pos.2 h
      constructor
      · intro e; have : (enter.filter (uses ip)).card = 1 := by exact_mod_cast e.symm
        omega
      · intro e; have : (enter.filter (uses ip)).card = 1 := by omega
        rw [this]; simp
    · have h0 : (enter.filter (uses ip)).card = 0 :=
        Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 h)
      simp [h0]
  have hterm : ∀ ip ∈ (Finset.univ : Finset N.Path),
      (if (enter.filter (uses ip)).Nonempty then (1 : ℝ) else 0) * x ip ≤
        ((enter.filter (uses ip)).card : ℝ) * x ip :=
    fun ip _ => mul_le_mul_of_nonneg_right (hle ip) (hx.1 ip)
  refine ⟨Finset.sum_le_sum hterm, ?_⟩
  unfold Inst.G1
  rw [Finset.sum_eq_sum_iff_of_le hterm]
  constructor
  · intro h ip hpos
    have := h ip (Finset.mem_univ _)
    exact (heq ip).1 (mul_right_cancel₀ hpos.ne' this)
  · intro h ip _
    rcases (hx.1 ip).lt_or_eq with hpos | hz
    · rw [(heq ip).2 (h ip hpos)]
    · rw [← hz]; simp
