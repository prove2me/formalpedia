-- Prove2me | solution 1 for combine_gap_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:49.572395+00:00
-- url     : https://prove2.me/submissions/62346fef-6df3-41f5-a488-8cd41274ac76

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {N a c₁ r g h lam Λ ρ : ℝ} (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁)
    (hr : a ^ 2 + c₁ ^ 2 = r ^ 2) (hr0 : 0 ≤ r) (hg : 0 < g) (hh : 0 ≤ h) (hlam : 0 < lam)
    (hΛ : 0 ≤ Λ) (hρ : ρ ≤ lam / 4) (hhs : h * (lam + Λ) * (Λ + ρ) ≤ g * lam / 4)
    (h1 : g * c₁ - h * (Λ + ρ) * r ≤ N) (h2 : h * (lam * a - Λ * c₁ - ρ * r) ≤ N) :
    h * g * lam / (2 * (g + h * (lam + Λ))) * r ≤ N := by
  have hac : r ≤ a + c₁ := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonneg ha hc₁]
  have hpos : 0 < 2 * (g + h * (lam + Λ)) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  -- `N ≥ h(λ - ρ) r - h(λ + Λ) c₁` and `g c₁ ≤ N + h(Λ+ρ) r`
  have h3 : h * (lam - ρ) * r - h * (lam + Λ) * c₁ ≤ N := by
    nlinarith [mul_nonneg (mul_nonneg hh hlam.le) (sub_nonneg.2 (by linarith : r - c₁ ≤ a))]
  have h4 : g * N ≥ g * (h * (lam - ρ) * r) - h * (lam + Λ) * (N + h * (Λ + ρ) * r) := by
    nlinarith [mul_nonneg hh (by positivity : (0 : ℝ) ≤ lam + Λ)]
  have h5 : h * (lam + Λ) * (h * (Λ + ρ) * r) ≤ h * (g * lam / 4) * r := by
    have := mul_le_mul_of_nonneg_left hhs (mul_nonneg hh hr0)
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hh hr0) hg.le]
