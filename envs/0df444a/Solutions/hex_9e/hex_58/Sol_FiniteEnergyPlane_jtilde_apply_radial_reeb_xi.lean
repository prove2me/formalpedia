-- Prove2me | solution 1 for FiniteEnergyPlane.jtilde_apply_radial_reeb_xi
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T16:59:53.9748+00:00
-- url     : https://prove2.me/submissions/c2cdc89a-79ed-4a77-83e6-4f9c20996d15

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.Tactic
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec



/-! Elementary plumbing for `exists_jtilde_complex_frame` (FRM session): bilinearity of `ω₀` on
`V 1`, the coordinates `xiCoordC` in terms of `ω₀`, and the defining property of `scaleToS`. -/

namespace FiniteEnergyPlane

open scoped ContDiff

lemma frm_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

lemma frm_om_add_left (u v w : V 1) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
lemma frm_om_add_right (u v w : V 1) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
lemma frm_om_sub_left (u v w : V 1) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
lemma frm_om_sub_right (u v w : V 1) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
lemma frm_om_smul_left (a : ℝ) (u w : V 1) : omega0 (a • u) w = a * omega0 u w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma frm_om_smul_right (a : ℝ) (u w : V 1) : omega0 w (a • u) = a * omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma frm_om_neg_right (u w : V 1) : omega0 w (-u) = - omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.neg_apply]; ring
lemma frm_om_anti (u v : V 1) : omega0 u v = - omega0 v u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
lemma frm_om_self (u : V 1) : omega0 u u = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
lemma frm_om_zero_right (u : V 1) : omega0 u 0 = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.zero_apply]; ring

lemma frm_liouvilleCLM_apply (x v : V 1) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

/-- The first frame vector `Z₁` of `ξ`, transported to `V 1`. -/
noncomputable abbrev frmZ1 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))

/-- The second frame vector `Z₂` of `ξ`, transported to `V 1`. -/
noncomputable abbrev frmZ2 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))

lemma frm_xiCoordC (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v = ⟨omega0 v (frmZ2 H x), omega0 (frmZ1 H x) v⟩ := by
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, frm_omega0_eq, frmZ1, frmZ2]
  rfl

lemma frm_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma frm_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  rw [hu t ⟨ht, hHt⟩, hu (scaleToS H y) (frm_scale_spec H hH y hy)]

/-- On `S`, `scaleToS = 1` and `proj = id`. -/
lemma frm_scale_one {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : scaleToS H x = 1 ∧ proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have h1 : scaleToS H x = 1 := frm_scale_unique H hH x hx0 1 one_pos (by simpa using hx)
  exact ⟨h1, by simp [proj, h1]⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open scoped ContDiff

lemma frm_jtilde_apply (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (y v : V 1) :
    Jtilde H J y v =
      (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
          ((scaleToS H y)⁻¹ • reeb H (proj H y)) -
        (scaleToS H y * liouville (proj H y) v) • ((2 : ℝ) • y) +
        J (proj H y) (v -
          (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
            ((2 : ℝ) • y) -
          (scaleToS H y * liouville (proj H y) v) • ((scaleToS H y)⁻¹ • reeb H (proj H y))) := by
  simp only [Jtilde, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, frm_liouvilleCLM_apply,
    smul_eq_mul]

theorem jtilde_apply_radial_reeb_xi_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0) :
    Jtilde H J y ((2 : ℝ) • y) = (scaleToS H y)⁻¹ • reeb H (proj H y) ∧
      Jtilde H J y ((scaleToS H y)⁻¹ • reeb H (proj H y)) = -((2 : ℝ) • y) ∧
      ∀ v : V 1, IsInXi H (proj H y) v → Jtilde H J y v = J (proj H y) v := by
  obtain ⟨hr, hHx⟩ := frm_scale_spec H hH y hy
  have hx : proj H y = scaleToS H y • y := rfl
  have key := frm_jtilde_apply H J y
  set r := scaleToS H y with hrdef
  set x := proj H y with hxdef
  have hS : x ∈ energySurface H := by rw [hx]; exact hHx
  obtain ⟨-, hlR, hdR, -⟩ := reeb_spec H hH x hS
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hS
  have hDy : fderiv ℝ H x x = r * fderiv ℝ H x y := by
    have h := map_smul (fderiv ℝ H x) r y
    rw [smul_eq_mul, ← hx] at h
    exact h
  have hly : liouville x y = 0 := by
    rw [hx]; unfold liouville; rw [frm_om_smul_left, frm_om_self]; ring
  have hdy0 : fderiv ℝ H x y ≠ 0 := by
    intro h; rw [h, mul_zero] at hDy; linarith
  have hr0 : r ≠ 0 := hr.ne'
  have hl2 : liouville x ((2 : ℝ) • y) = 0 := by
    unfold liouville at hly ⊢; rw [frm_om_smul_right]; linarith
  have hd2 : fderiv ℝ H x ((2 : ℝ) • y) = 2 * fderiv ℝ H x y := by
    rw [map_smul, smul_eq_mul]
  have hlR' : liouville x (r⁻¹ • reeb H x) = r⁻¹ := by
    unfold liouville at hlR ⊢; rw [frm_om_smul_right]; rw [mul_div_assoc, hlR, mul_one]
  have hdR' : fderiv ℝ H x (r⁻¹ • reeb H x) = 0 := by
    rw [map_smul, hdR, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hα : r / (2 * fderiv ℝ H x x) * (2 * fderiv ℝ H x y) = 1 := by
      rw [hDy]; field_simp
    rw [key, hd2, hl2, hα]; simp
  · rw [key, hdR', hlR', mul_inv_cancel₀ hr0]; simp
  · intro v hv
    obtain ⟨hlv, hdv⟩ := hv
    rw [key, hdv, hlv]; simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0) :
    Jtilde H J y ((2 : ℝ) • y) = (scaleToS H y)⁻¹ • reeb H (proj H y) ∧
      Jtilde H J y ((scaleToS H y)⁻¹ • reeb H (proj H y)) = -((2 : ℝ) • y) ∧
      ∀ v : V 1, IsInXi H (proj H y) v → Jtilde H J y v = J (proj H y) v :=
  jtilde_apply_radial_reeb_xi_aux H hH J y hy
