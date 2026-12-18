-- Prove2me | solution 1 for SFTvsICL.proposition_g_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:15:36.381865+00:00
-- url     : https://prove2.me/submissions/4c78579e-0bf0-40fc-b0ea-be377290e5b4

import Mathlib

open Set Filter Topology

theorem solution (A : ℝ) (hA : 0 < A) :
    let f : ℝ → ℝ := fun x => (Real.sqrt (A + x) - Real.sqrt A) / x
    StrictAntiOn f (Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt A))) ∧
      Tendsto f atTop (𝓝 0) ∧ f '' Ioi 0 = Ioo 0 (1 / (2 * Real.sqrt A)) := by
  let g (x : ℝ) := 1 / (Real.sqrt (A + x) + Real.sqrt A)
  intro f
  have eq : EqOn f g (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    apply (div_eq_div_iff hx.ne' (by positivity : Real.sqrt (A+x) + Real.sqrt A ≠ 0)).mpr
    nlinarith [Real.sq_sqrt hA.le, Real.sq_sqrt (show 0 ≤ A+x by positivity)]
  have mono : StrictAntiOn g (Ici 0) := by
    intro x hx y _ hxy
    exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left
      (Real.sqrt_lt_sqrt (by simpa only [mem_Ici] using add_nonneg hA.le hx) (by linarith)) _)
  have g0 : g 0 = 1 / (2 * Real.sqrt A) := by simp [g, two_mul]
  refine ⟨?_, ?_, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx y hy hxy
    rw [eq hx, eq hy]
    exact mono (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy
  · rw [← g0]
    have hc : ContinuousAt g 0 := by unfold g; fun_prop (disch := positivity)
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun x hx => (eq hx).symm)
  · have hg : Tendsto g atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_left _ A tendsto_id))
    exact hg.congr' ((eventually_gt_atTop 0).mono fun x hx => (eq hx).symm)
  · rintro _ ⟨x,hx,rfl⟩
    rw [eq hx, ← g0]
    exact ⟨by unfold g; positivity, mono (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hx) hx⟩
  · rintro y ⟨hy,hy'⟩
    have hlt : Real.sqrt A < 1 / y - Real.sqrt A := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt A)).mp hy'
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hy]
      nlinarith
    let x := (1 / y - Real.sqrt A)^2 - A
    have hx : x ∈ Ioi 0 := by
      change 0 < (1 / y - Real.sqrt A)^2 - A
      nlinarith [Real.sq_sqrt hA.le,Real.sqrt_nonneg A]
    refine ⟨x,hx,?_⟩
    rw [eq hx]
    unfold g x
    rw [show A + ((1/y - Real.sqrt A)^2 - A) = (1/y - Real.sqrt A)^2 by ring, Real.sqrt_sq ((Real.sqrt_nonneg A).trans hlt.le), sub_add_cancel, one_div_one_div]
