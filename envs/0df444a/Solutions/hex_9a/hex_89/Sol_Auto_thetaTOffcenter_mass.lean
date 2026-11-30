-- Prove2me | solution 1 for Auto.thetaTOffcenter_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:15.302114+00:00
-- url     : https://prove2.me/submissions/f0721372-dbab-4f6a-a731-abdf01736d71

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_af.hex_dc.Thm_Auto_thetaTOffcenter_sq_eq_scaled
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R v : ℝ) (hR : 0 < R) :
    ∫ t : ℝ in Set.Icc 1 2, bracketBump (v - t * R) ^ 2 ≤ 2 * R⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ bracketBump (v - t * R) ^ 2
  let f : ℝ → ℝ := fun t ↦ R⁻¹ *
    scaledBracketBumpReal 2 R⁻¹ (v / R - t)
  have hf : Integrable f := by
    have hbase := aux_integrable_scaledBracketBumpReal_translate 2 R⁻¹ (v / R)
      (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hR)
    exact hbase.const_mul R⁻¹
  have hfg : f = g := by
    funext t
    dsimp [f, g]
    rw [thetaTOffcenter_sq_eq_scaled]
    unfold scaledBracketBumpReal
    norm_num only [inv_one, one_mul]
    have harg : (R⁻¹)⁻¹ * (v / R - t) = v - t * R := by
      field_simp [hR.ne']
    rw [harg]
    field_simp [hR.ne']
  have hg : Integrable g := by rw [← hfg]; exact hf
  have hnonneg (t : ℝ) : 0 ≤ g t := sq_nonneg _
  have hfull : ∫ t : ℝ, g t = 2 * R⁻¹ := by
    rw [← hfg, integral_const_mul]
    have hval := aux_integral_scaledBracketBumpReal_eq 2 R⁻¹ (v / R)
      (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hR)
    rw [hval]
    ring
  change ∫ t : ℝ in Set.Icc 1 2, g t ≤ _
  rw [← hfull]
  exact MeasureTheory.setIntegral_le_integral hg (ae_of_all _ hnonneg)
end Auto
