-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_mean_smooth_verification_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:16:44.755202+00:00
-- url     : https://prove2.me/submissions/c1fa076e-6e7b-4995-a006-7f19e6a2b6b7

import Theorems.hex_79.hex_ec.Thm_LoeffenRenaud2010_Bridges_smooth_affine_lower_cutoff
import Theorems.hex_ee.hex_ae.Thm_LoeffenRenaud2010_Bridges_actual_generator_lower_splice
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Theorems.hex_70.hex_c7.Thm_LoeffenRenaud2010_Bridges_actual_global_smooth_affine_verification_upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (η : ℝ) (hη : 0 < η) (hC : Continuous w)
    (hC2 : ContDiffOn ℝ 2 w (Ioi (-η)))
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) :
    ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (w x : EReal) := by
  obtain ⟨f,hf,f0,f1,hOrd⟩ :=
    LoeffenRenaud2010.Bridges.smooth_affine_lower_cutoff w S K η hη hC2 hA
  let δ := min (η/2) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hd₁ : δ ≤ 1 := min_le_right _ _
  have hdη : δ ≤ η/2 := min_le_left _ _
  obtain ⟨hFin,hI⟩ := LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
    X.ν δ hd hd₁ X.ν_integrable hm
  have hGf (z : ℝ) (hz : 0 ≤ z) : 1 ≤ deriv f z ∧
      X.GeneratorIntegrable f z ∧ X.generator f z ≤ q*f z := by
    obtain ⟨hdw,hIw,hUw⟩ := hG z hz
    obtain ⟨he,hde,hIf,hUf⟩ :=
      LoeffenRenaud2010.Bridges.actual_generator_lower_splice X w f S K δ z hd hz hf.continuous.measurable
        hFin hI (fun y hy => f1 y (by linarith)) (fun y => (hOrd y).1) (fun y => (hOrd y).2) hIw
    exact ⟨hde.symm ▸ hdw,hIf,he.symm ▸ hUf.trans hUw⟩
  have h := LoeffenRenaud2010.Bridges.actual_global_smooth_affine_verification_upper
      X hX hcomplete q hq S K hK hK1 hm f (3*η/4) (by positivity) hf f0
        (fun y => (hOrd y).1) hGf
  intro x hx D hD
  rw [← f1 x (by linarith)]
  exact h x hx D hD
