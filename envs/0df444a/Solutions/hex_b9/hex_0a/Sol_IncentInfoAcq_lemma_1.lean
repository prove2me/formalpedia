-- Prove2me | solution 1 for IncentInfoAcq.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:17.916839+00:00
-- url     : https://prove2.me/submissions/d1a645ba-1f2b-4395-a2d0-0efbc46913c8

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity


open IncentInfoAcq MeasureTheory Set Filter Topology

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∀ x lam : ℝ, 0 ≤ x → 0 < lam → 0 < ϕ (lam * x) →
      HasDerivAt (fun u => Real.log (ϕ (Real.exp u * x))) (-etaReal ϕ (lam * x)) (Real.log lam) ∧
        eta ϕ (lam * x) = ((etaReal ϕ (lam * x) : ℝ) : EReal)) ∧
    (∀ x1 x2 lam : ℝ, 0 ≤ x1 → x1 ≤ x2 → 0 < lam → 0 < ϕ (lam * x2) →
      ∃ D : ℝ, HasDerivAt (fun μ => sigDens ϕ x1 0 μ / sigDens ϕ x2 0 μ) D lam ∧
        (0 ≤ D ↔ eta ϕ (lam * x1) ≤ eta ϕ (lam * x2))) ∧
    (∀ x1 x2 a b : ℝ, 0 ≤ x1 → x1 ≤ x2 → 0 < a → a < b → (∀ μ ∈ Set.Icc a b, 0 < ϕ (μ * x2)) →
      (MonotoneOn (fun μ => sigDens ϕ x1 0 μ / sigDens ϕ x2 0 μ) (Set.Icc a b) ↔
        ∀ μ ∈ Set.Icc a b, eta ϕ (μ * x1) ≤ eta ϕ (μ * x2))) := by
  have hdiff := hϕ.1.differentiable one_ne_zero
  constructor
  · intro x l _ hl hp
    refine ⟨?_, by rw [eta, if_neg hp.ne']⟩
    have h := (Real.hasDerivAt_exp (Real.log l)).mul_const x
    rw [Real.exp_log hl] at h
    have hh := ((hdiff (Real.exp (Real.log l) * x)).hasDerivAt.comp (Real.log l) h).log
      (by simpa [Function.comp_def, Real.exp_log hl] using hp.ne')
    simp only [Function.comp_def, Real.exp_log hl] at hh
    convert hh using 1
    unfold etaReal
    ring
  have hpoint : ∀ x1 x2 l : ℝ, 0 ≤ x1 → x1 ≤ x2 → 0 < l → 0 < ϕ (l * x2) →
      ∃ D : ℝ, HasDerivAt (fun μ => sigDens ϕ x1 0 μ / sigDens ϕ x2 0 μ) D l ∧
        (0 ≤ D ↔ eta ϕ (l * x1) ≤ eta ϕ (l * x2)) := by
    intro a b l ha hab hl hb
    have hpa := hb.trans_le (hϕ.2.2.2.2.2 (mul_nonneg hl.le ha) (mul_nonneg hl.le (ha.trans hab))
      (mul_le_mul_of_nonneg_left hab hl.le))
    have hd (x : ℝ) : HasDerivAt (fun μ => ϕ (μ * x)) (deriv ϕ (l * x) * x) l := by
      simpa [Function.comp_def] using (hdiff (l * x)).hasDerivAt.comp l ((hasDerivAt_id' l).mul_const x)
    refine ⟨_, ((hd a).div (hd b) hb.ne').congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [lt_mem_nhds hl] with μ hμ
      exact show sigDens ϕ a 0 μ / sigDens ϕ b 0 μ = _ by
        simp only [sigDens, sub_zero, Pi.div_apply]
        exact mul_div_mul_left _ _ (ne_of_gt hμ)
    · rw [eta, if_neg hpa.ne', eta, if_neg hb.ne', EReal.coe_le_coe_iff, etaReal, etaReal,
        div_le_div_iff₀ hpa hb, le_div_iff₀ (sq_pos_of_pos hb), zero_mul]
      rw [← mul_le_mul_iff_right₀ hl, mul_zero]
      constructor <;> intro h <;> linarith only [h]
  refine ⟨hpoint, ?_⟩
  intro x y a b hx hxy ha hab hp
  let f := fun μ => sigDens ϕ x 0 μ / sigDens ϕ y 0 μ
  have hd (z : ℝ) (hz : z ∈ Icc a b) := hpoint x y z hx hxy (ha.trans_le hz.1) (hp z hz)
  constructor
  · intro hm z hz
    obtain ⟨D,hD,he⟩ := hd z hz
    apply he.mp
    rw [← hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab z hz)]
    exact hm.derivWithin_nonneg
  · intro he
    have hdiff' : DifferentiableOn ℝ f (Icc a b) := fun z hz =>
      (hd z hz).choose_spec.1.differentiableAt.differentiableWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff'.continuousOn (hdiff'.mono interior_subset)
    intro z hz
    obtain ⟨D,hD,h⟩ := hd z (interior_subset hz)
    exact hD.deriv.symm ▸ h.mpr (he z (interior_subset hz))
