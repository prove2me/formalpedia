-- Prove2me | solution 1 for FiniteEnergyPlane.piDs_shiftA_comp_affine
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T12:45:14.404988+00:00
-- url     : https://prove2.me/submissions/28593ca9-d2da-448b-b150-cf11538a4c8f

import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem fwb_proj_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) : proj H (c • y) = proj H y := by
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have e2 : ∃ r : ℝ, 0 < r ∧ H (r • (c • y)) = 1 :=
    ⟨r / c, div_pos hr0 hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hr1⟩
  have h1 : scaleToS H y = r := by
    unfold scaleToS
    rw [dif_pos e1]
    exact hru _ (Classical.choose_spec e1)
  have h2 : scaleToS H (c • y) = r / c := by
    unfold scaleToS
    rw [dif_pos e2]
    have hs2 := Classical.choose_spec e2
    have := hru (Classical.choose e2 * c) ⟨mul_pos hs2.1 hc, by rw [← smul_smul]; exact hs2.2⟩
    rw [← this, mul_div_cancel_right₀ _ hc.ne']
  unfold proj
  rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']

theorem fwb_liouville_smul {n : ℕ} (x v : V n) (δ : ℝ) :
    liouville x (δ • v) = δ * liouville x v := by
  simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

theorem fwb_piXi_smul {n : ℕ} (H : V n → ℝ) (x v : V n) (δ : ℝ) :
    piXi H x (δ • v) = δ • piXi H x v := by
  simp only [piXi, fwb_liouville_smul, smul_sub, smul_smul]

theorem fwb_xiCoordC_smul (H : V 1 → ℝ) (x v : V 1) (δ : ℝ) :
    xiCoordC H x (δ • v) = (δ : ℂ) * xiCoordC H x v := by
  apply Complex.ext <;>
  simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4] <;> ring

theorem piDs_shiftA_comp_affine_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) := by
  set A : ℂ → ℂ := fun w => a + (δ : ℂ) * w with hA
  set g : ℂ → V 1 := fun z => proj H (u z) with hg
  have hAc : Continuous A := continuous_const.add (continuous_const.mul continuous_id)
  have hev : ∀ᶠ y in 𝓝 w, u (A y) ≠ 0 := hAc.continuousAt.eventually hu0
  have heq : (fun y => proj H (shiftA c u (A y))) =ᶠ[𝓝 w] fun y => g (A y) := by
    filter_upwards [hev] with y hy
    exact fwb_proj_smul H hH _ (Real.exp_pos _) _ hy
  have hpt : proj H (shiftA c u (A w)) = g (A w) := heq.self_of_nhds
  have hAd : HasFDerivAt A ((δ : ℂ) • (ContinuousLinearMap.id ℝ ℂ)) w := by
    have h1 : HasFDerivAt (fun y : ℂ => (δ : ℂ) * y) ((δ : ℂ) • ContinuousLinearMap.id ℝ ℂ) w :=
      ((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := w)).const_smul (δ : ℂ)
    exact h1.const_add a
  have hcomp := HasFDerivAt.comp w (g := g) hd.hasFDerivAt hAd
  have hds : ds (fun y => proj H (shiftA c u (A y))) w = δ • ds g (A w) := by
    unfold ds
    rw [heq.fderiv_eq]
    change fderiv ℝ (g ∘ A) w 1 = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]
    have key : (δ : ℂ) = δ • (1 : ℂ) := by simp
    exact (congrArg (fderiv ℝ g (A w)) key).trans ((fderiv ℝ g (A w)).map_smul δ 1)
  show xiCoordC H (proj H (shiftA c u (A w)))
      (piXi H (proj H (shiftA c u (A w))) (ds (fun y => proj H (shiftA c u (A y))) w)) = _
  rw [hds, hpt, fwb_piXi_smul, fwb_xiCoordC_smul]
  rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) :=
  piDs_shiftA_comp_affine_aux H hH u c δ a w hu0 hd
