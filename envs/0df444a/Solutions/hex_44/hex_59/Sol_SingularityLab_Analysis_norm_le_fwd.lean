-- Prove2me | solution 1 for SingularityLab.Analysis.norm_le_fwd
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:19:53.060369+00:00
-- url     : https://prove2.me/submissions/f0604ec1-912f-4b9e-9ac3-17ec503c05f1

import Mathlib


section




namespace SingularityLab.Analysis

open Set Metric Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem gronwallBound_le_simple {δ K η x : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hx : 0 ≤ x) : gronwallBound δ K η x ≤ (δ + η * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · subst h
    rw [gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    have he1 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx)
    have hkey : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (K * x)
      nlinarith
    have h3 : η / K * (Real.exp (K * x) - 1) ≤ η * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith [mul_le_mul_of_nonneg_left hkey hη]
    nlinarith

/-- **Forward Grönwall bound** on `[a, a+T]`. -/
private theorem __p2m_sourceProof_51b74b5b8e2018a1 {r r' : ℝ → G} {a T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hd : ∀ t ∈ Icc a (a + T), HasDerivWithinAt r (r' t) (Icc a (a + T)) t)
    (hb : ∀ t ∈ Icc a (a + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r a‖ ≤ δ) :
    ∀ t ∈ Icc a (a + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by
  intro t ht
  have hc : ContinuousOn r (Icc a (a + T)) := fun s hs => (hd s hs).continuousWithinAt
  have hr : ∀ x ∈ Ico a (a + T), HasDerivWithinAt r (r' x) (Ici x) x := fun x hx =>
    (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hr h0
    (fun x hx => hb x (Ico_subset_Icc_self hx)) t ht
  have hta : 0 ≤ t - a := by linarith [ht.1]
  calc ‖r t‖ ≤ gronwallBound δ K η (t - a) := hg
    _ ≤ (δ + η * (t - a)) * Real.exp (K * (t - a)) := gronwallBound_le_simple hη hK hta
    _ ≤ (δ + η * T) * Real.exp (K * T) := by
      have h1 : t - a ≤ T := by linarith [ht.2]
      gcongr



end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_51b74b5b8e2018a1) := @SingularityLab.Analysis.__p2m_sourceProof_51b74b5b8e2018a1
