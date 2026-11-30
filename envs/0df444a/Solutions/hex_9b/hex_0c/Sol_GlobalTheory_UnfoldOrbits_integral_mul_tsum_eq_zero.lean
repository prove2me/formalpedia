-- Prove2me | solution 1 for GlobalTheory.UnfoldOrbits.integral_mul_tsum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:49:48.184942+00:00
-- url     : https://prove2.me/submissions/566f066c-abc4-4b24-92be-55663321d579

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
import Theorems.hex_6a.hex_bf.Thm_GlobalTheory_UnfoldOrbits_tsum_setLIntegral_enorm_mul
import Theorems.hex_8d.hex_61.Thm_GlobalTheory_UnfoldOrbits_tsum_orbit_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
namespace GlobalTheory.UnfoldOrbits
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] (𝓕 : Set G) (Q : Type) [Countable Q]
    (act : Q → Γ → Q) (T : Q → G → ℂ) (f : G → ℂ),
    IsFundamentalDomain Γ 𝓕 μ → (∀ q, act q 1 = q) → (∀ q a b, act (act q a) b = act q (a * b)) →
    (∀ q (δ : Γ) x, T q ((δ : G) * x) = T (act q δ) x) → (∀ q, AEStronglyMeasurable (T q) μ) →
    (∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) → AEStronglyMeasurable f μ →
    ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ ≠ ⊤ →
    (∀ q (S : Subgroup G), (∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q ⟨g, hg⟩ = q) → ∀ D : Set G, IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * T q x) D μ → ∫ x in D, f x * T q x ∂μ = 0) →
    ∫ x in 𝓕, f x * ∑' q, T q x ∂μ = 0 := by
  intro G _ _ _ _ _ Γ _ μ _ 𝓕 Q _ act T f h𝓕 h1 hm hT hTm hf hfm hfin hvan
  classical
  have hL := tsum_setLIntegral_enorm_mul μ 𝓕 T f hTm hfm
  have hfin' : ∑' q, ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ ≠ ⊤ := by rw [hL]; exact hfin
  have e1 : ∫ x in 𝓕, f x * ∑' q, T q x ∂μ = ∑' q, ∫ x in 𝓕, f x * T q x ∂μ := by
    simp_rw [← tsum_mul_left]
    exact integral_tsum (fun q => (hfm.mul (hTm q)).restrict) hfin'
  have hsum : Summable (fun q => ∫ x in 𝓕, f x * T q x ∂μ) := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin') (fun q => ?_)
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    simp only [ofReal_norm]
  rw [e1]

  let g : Q → Set Q := fun q => {q' | ∃ γ, act q γ = q'}
  have hfib : ∀ q₀, g ⁻¹' {g q₀} = g q₀ := by
    intro q₀
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have : q ∈ g q := ⟨1, h1 q⟩
      rwa [h] at this
    · rintro ⟨γ, rfl⟩
      ext q'
      constructor
      · rintro ⟨δ, rfl⟩
        exact ⟨γ * δ, (hm _ _ _).symm⟩
      · rintro ⟨δ, rfl⟩
        refine ⟨γ⁻¹ * δ, ?_⟩
        show act (act q₀ γ) (γ⁻¹ * δ) = act q₀ δ
        rw [hm, mul_inv_cancel_left]
  have H := hsum.hasSum.tsum_fiberwise g
  have H0 : (fun c => ∑' b : ↑(g ⁻¹' {c}), ∫ x in 𝓕, f x * T b x ∂μ) = fun _ => 0 := by
    funext c
    by_cases hc : ∃ q₀, g q₀ = c
    · obtain ⟨q₀, rfl⟩ := hc
      rw [hfib q₀]
      exact tsum_orbit_eq_zero Γ μ 𝓕 act T f h𝓕 h1 hm hT hTm hf hfm hfin hvan q₀
    · have : g ⁻¹' {c} = ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨q, h⟩
      rw [this]
      simp
  rw [H0] at H
  exact H.unique hasSum_zero
end GlobalTheory.UnfoldOrbits
