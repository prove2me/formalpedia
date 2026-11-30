-- Prove2me | solution 1 for hasDerivAt_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:03.92288+00:00
-- url     : https://prove2.me/submissions/9785022e-6852-4b11-8024-c8f94ffea204

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8f.hex_b3.Thm_mob_denom_ne_zero
public import Theorems.hex_80.hex_47.Thm_hasDerivAt_mob

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {c : ℂ} (hc : ‖c‖ < 1) :
    HasDerivAt (fun ζ => mob (-(-c ^ 2)) (mob (-c) ζ ^ 2))
      (2 * c / (1 + (starRingEnd ℂ) c * c)) 0 := by
  have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
  have hw : ‖-(-c ^ 2)‖ < 1 := by
    rw [neg_neg, norm_pow]; nlinarith [norm_nonneg c]
  have hc2 : ‖c ^ 2‖ < 1 := by rwa [neg_neg] at hw
  have h1 := hasDerivAt_mob hc' (z := 0) (by simp)
  have h2 : HasDerivAt (fun ζ => ζ ^ 2) (2 * mob (-c) 0) (mob (-c) 0) := by
    simpa using hasDerivAt_pow 2 (mob (-c) 0)
  have h3 := hasDerivAt_mob hw (z := mob (-c) 0 ^ 2) (by simpa using hc2)
  have h := h3.comp (0 : ℂ) (h2.comp (0 : ℂ) h1)
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h
  · funext ζ
    rfl
  simp only [mob_zero, neg_neg, map_neg, map_pow, mul_zero, sub_zero]
  have hden : 1 + (starRingEnd ℂ) c * c ≠ 0 := by
    rw [conj_mul']
    have : (0 : ℝ) ≤ ‖c‖ ^ 2 := by positivity
    intro h
    have h' : ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    have : (1 + ‖c‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h'
    linarith
  have hden2 : 1 - (starRingEnd ℂ) c * c ≠ 0 := by
    have := mob_denom_ne_zero hc hc
    exact this
  have hden3 : 1 - (starRingEnd ℂ) c ^ 2 * c ^ 2 ≠ 0 := by
    have : 1 - (starRingEnd ℂ) c ^ 2 * c ^ 2 =
        (1 - (starRingEnd ℂ) c * c) * (1 + (starRingEnd ℂ) c * c) := by ring
    rw [this]; exact mul_ne_zero hden2 hden
  have hden4 : 1 - -(starRingEnd ℂ) c ^ 2 * -c ^ 2 ≠ 0 := by
    have : 1 - -(starRingEnd ℂ) c ^ 2 * -c ^ 2 = 1 - (starRingEnd ℂ) c ^ 2 * c ^ 2 := by ring
    rw [this]; exact hden3
  generalize (starRingEnd ℂ) c = d at *
  have hden' : 1 + c * d ≠ 0 := by rwa [mul_comm]
  have hden3' : 1 - c ^ 2 * d ^ 2 ≠ 0 := by rwa [mul_comm]
  have hfac : 1 - c ^ 2 * d ^ 2 = (1 - d * c) * (1 + c * d) := by ring
  field_simp [hden, hden3]
  ring
