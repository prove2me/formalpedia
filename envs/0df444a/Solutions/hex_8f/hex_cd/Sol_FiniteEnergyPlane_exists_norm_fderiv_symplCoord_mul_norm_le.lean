-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_fderiv_symplCoord_mul_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:23:10.917085+00:00
-- url     : https://prove2.me/submissions/ef78b3a9-c80e-431e-bec4-0efc0fed5046

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_24.hex_a7.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul



/-! # Σ: `‖D(aCoord, proj)(y)‖ ‖y‖` is bounded. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

namespace KBCS

variable {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
include hH

lemma contDiffAt_ap {y : V n} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V n => (aCoord H z, proj H z)) y := by
  obtain ⟨h1, h2⟩ := contDiffAt_aCoord_proj H hH y hy
  exact h1.prodMk h2

lemma fderiv_ap_smul {y : V n} (hy : y ≠ 0) {l : ℝ} (hl : 0 < l) :
    l • fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) (l • y) =
      fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) y := by
  rw [← fderiv_comp_smul]
  have hev : (fun z => (aCoord H (l • z), proj H (l • z))) =ᶠ[𝓝 y]
      fun z => (aCoord H z, proj H z) + (Real.log l / 2, (0 : V n)) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    have hl' : l = Real.exp (2 * (Real.log l / 2)) := by
      rw [show 2 * (Real.log l / 2) = Real.log l by ring, Real.exp_log hl]
    obtain ⟨hp, ha⟩ := proj_aCoord_exp_smul H hH (Real.log l / 2) z hz
    rw [← hl'] at hp ha
    simp only [hp, ha, Prod.mk_add_mk, add_zero]
  exact hev.fderiv_eq.trans (fderiv_add_const _)

theorem sig_aux :
    ∃ K : ℝ, ∀ y : V n, y ≠ 0 →
      ‖fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) y‖ * ‖y‖ ≤ K := by
  set σ := fun z : V n => (aCoord H z, proj H z)
  have hcont : ContinuousOn (fun y => ‖fderiv ℝ σ y‖) (sphere (0 : V n) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_mem_sphere hy one_ne_zero
    exact ((contDiffAt_ap H hH hy0).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨K, hK⟩ := ((isCompact_sphere (0 : V n) 1).image_of_continuousOn hcont).bddAbove
  refine ⟨K, fun y hy => ?_⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  set y₁ : V n := ‖y‖⁻¹ • y
  have hy₁ : y₁ ∈ sphere (0 : V n) 1 := by
    simp [y₁, norm_smul, inv_mul_cancel₀ hn.ne']
  have hy₁0 : y₁ ≠ 0 := ne_of_mem_sphere hy₁ one_ne_zero
  have hyy : y = ‖y‖ • y₁ := by simp [y₁, smul_smul, mul_inv_cancel₀ hn.ne']
  have hs := fderiv_ap_smul H hH hy₁0 hn
  rw [← hyy] at hs
  calc ‖fderiv ℝ σ y‖ * ‖y‖ = ‖‖y‖ • fderiv ℝ σ y‖ := by
        rw [norm_smul, norm_norm, mul_comm]
    _ = ‖fderiv ℝ σ y₁‖ := by rw [hs]
    _ ≤ K := hK ⟨y₁, hy₁, rfl⟩

end KBCS

end

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ K : ℝ, ∀ y : V n, y ≠ 0 → ‖fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) y‖ * ‖y‖ ≤ K :=
  KBCS.sig_aux H hH
