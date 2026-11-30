-- Prove2me | solution 1 for GlobalTheory.eventually_eq_nhdsNE_of_meromorphic_of_eqOn_halfPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:23.614759+00:00
-- url     : https://prove2.me/submissions/d608db4a-bfc8-40ec-841a-36b79eae0235

import Mathlib
import Definitions.hex_ba.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane
import Theorems.hex_60.hex_12.Thm_GlobalTheory_meromorphicAt_of_pow_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (f g : ℂ → ℂ) (σ₀ : ℝ),
    (∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ (∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * f s) ∧
      DifferentiableOn ℂ H (Metric.ball s₁ r)) →
    (∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ (∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * g s) ∧
      DifferentiableOn ℂ H (Metric.ball s₁ r)) →
    (∀ s : ℂ, σ₀ < s.re → f s = g s) → ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, f t = g t := by
  intro f g σ₀ hf hg hfg s
  have hf' : ∀ x, MeromorphicAt f x := fun x => by
    obtain ⟨k, r, H, hr, h, hH⟩ := hf x
    exact meromorphicAt_of_pow_mul_eq hr h hH
  have hg' : ∀ x, MeromorphicAt g x := fun x => by
    obtain ⟨k, r, H, hr, h, hH⟩ := hg x
    exact meromorphicAt_of_pow_mul_eq hr h hH
  have hm : MeromorphicOn (f - g) Set.univ := fun x _ => (hf' x).sub (hg' x)
  by_contra hne
  have h1 : meromorphicOrderAt (f - g) s ≠ ⊤ := by
    intro h
    rw [meromorphicOrderAt_eq_top_iff] at h
    apply hne
    filter_upwards [h] with t ht
    exact sub_eq_zero.mp ht
  have h2 : meromorphicOrderAt (f - g) ((σ₀ + 1 : ℝ) : ℂ) ≠ ⊤ :=
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s)
      (Set.mem_univ _) h1
  apply h2
  rw [meromorphicOrderAt_eq_top_iff]
  have ho : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : {z : ℂ | σ₀ < z.re} ∈ 𝓝 ((σ₀ + 1 : ℝ) : ℂ) := ho.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with t ht
  exact sub_eq_zero.mpr (hfg t ht)
end GlobalTheory
