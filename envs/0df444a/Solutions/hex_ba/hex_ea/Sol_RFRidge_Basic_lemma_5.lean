-- Prove2me | solution 1 for RFRidge.Basic.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:17:41.133895+00:00
-- url     : https://prove2.me/submissions/d749726a-35ef-4f6a-90fc-3c171366aec4

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace RFRidge.Basic

/-- Lemma 5, p. 22: for a positive bounded operator `L` on a Hilbert space, `P f_ρ = L^r g` (Eq. (15)) with
`1/2 ≤ r ≤ 1` and `‖g‖ ≤ R`, and every `λ > 0`, `‖L L_λ^{-1} P f_ρ − P f_ρ‖ ≤ R λ^r`, where
`L L_λ^{-1} = L (L + λI)^{-1}` is the functional calculus of `t ↦ t / (t + λ)`. The vector `h` stands for
`P f_ρ`. Posed on a complex Hilbert space. -/
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (hL : 0 ≤ L) (r R : ℝ) (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (g h : E) (hh : h = (L ^ r) g) (hg : ‖g‖ ≤ R) (lam : ℝ) (hlam : 0 < lam) :
    ‖(cfc (fun t : ℝ => t / (t + lam)) L) h - h‖ ≤ R * lam ^ r  := by
  classical
  have hspec : ∀ x ∈ spectrum ℝ L, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hL hx
  have hr0' : 0 ≤ r := by linarith
  have hpc : Continuous (fun x : ℝ => x ^ r) := Real.continuous_rpow_const hr0'
  have hfc : ContinuousOn (fun t : ℝ => t / (t + lam)) (spectrum ℝ L) := by
    refine ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const) ?_
    intro x hx
    have := hspec x hx
    show x + lam ≠ 0
    exact ne_of_gt (by linarith)
  have hLr : L ^ r = cfc (fun x : ℝ => x ^ r) L := CFC.rpow_eq_cfc_real hL
  rw [hh, hLr]
  have hmul : cfc (fun t : ℝ => t / (t + lam)) L * cfc (fun x : ℝ => x ^ r) L
      = cfc (fun t : ℝ => t / (t + lam) * t ^ r) L :=
    (cfc_mul (fun t : ℝ => t / (t + lam)) (fun x : ℝ => x ^ r) L hfc hpc.continuousOn).symm
  have hmc : ContinuousOn (fun t : ℝ => t / (t + lam) * t ^ r) (spectrum ℝ L) := hfc.mul hpc.continuousOn
  have hsub : cfc (fun t : ℝ => t / (t + lam) * t ^ r - t ^ r) L
      = cfc (fun t : ℝ => t / (t + lam) * t ^ r) L - cfc (fun x : ℝ => x ^ r) L :=
    cfc_sub (fun t : ℝ => t / (t + lam) * t ^ r) (fun x : ℝ => x ^ r) L hmc hpc.continuousOn
  have key : (cfc (fun t : ℝ => t / (t + lam)) L) ((cfc (fun x : ℝ => x ^ r) L) g) - (cfc (fun x : ℝ => x ^ r) L) g
      = (cfc (fun t : ℝ => t / (t + lam) * t ^ r - t ^ r) L) g := by
    rw [hsub, ← hmul]
    simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
  rw [key]
  have hpt : ∀ x ∈ spectrum ℝ L, ‖x / (x + lam) * x ^ r - x ^ r‖ ≤ lam ^ r := by
    intro x hx
    have hx0 := hspec x hx
    have hxl : 0 < x + lam := by linarith
    have hid : x / (x + lam) * x ^ r - x ^ r = -(lam * x ^ r / (x + lam)) := by
      field_simp
      ring
    rw [hid, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hxl]
    rcases hx0.eq_or_lt with h0 | hpos
    · subst h0
      rw [Real.zero_rpow (by linarith)]
      simp
      positivity
    · have hamgm : x ^ r * lam ^ (1 - r) ≤ r * x + (1 - r) * lam := by
        have := Real.geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r) (p₁ := x) (p₂ := lam)
          hr0' (by linarith) hpos.le hlam.le (by ring)
        exact this
      have hl : lam = lam ^ r * lam ^ (1 - r) := by
        rw [← Real.rpow_add hlam]
        simp
      have h2 : r * x + (1 - r) * lam ≤ x + lam := by nlinarith
      calc lam * x ^ r = lam ^ r * (x ^ r * lam ^ (1 - r)) := by
            conv_lhs => rw [hl]
            ring
        _ ≤ lam ^ r * (x + lam) := by
            apply mul_le_mul_of_nonneg_left (hamgm.trans h2) (by positivity)
  have hn : ‖cfc (fun t : ℝ => t / (t + lam) * t ^ r - t ^ r) L‖ ≤ lam ^ r :=
    norm_cfc_le (by positivity) hpt
  calc ‖(cfc (fun t : ℝ => t / (t + lam) * t ^ r - t ^ r) L) g‖
      ≤ ‖cfc (fun t : ℝ => t / (t + lam) * t ^ r - t ^ r) L‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ lam ^ r * R := mul_le_mul hn hg (norm_nonneg _) (by positivity)
    _ = R * lam ^ r := by ring


end RFRidge.Basic

