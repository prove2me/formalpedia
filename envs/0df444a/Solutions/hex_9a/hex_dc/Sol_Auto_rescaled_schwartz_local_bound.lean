-- Prove2me | solution 1 for Auto.rescaled_schwartz_local_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:10.23584+00:00
-- url     : https://prove2.me/submissions/b39a5171-b03b-483a-8cc6-786435b31b97

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_e5.hex_7e.Thm_Auto_schwartz_abs_le_inv_one_add_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (tau : SchwartzMap ℝ ℝ)
    (a r s : ℝ) (ha : 0 < a) (hr : r ∈ Set.Ioo (a / 2) (3 * a / 2)) :
    |-(r⁻¹ ^ 2) * tau (r⁻¹ * s)| ≤
      ((2 / a) ^ 2 *
        (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          (1 + (3 * a / 2) ^ 2)) * (1 + s ^ 2)⁻¹ := by
  have hrpos : 0 < r := lt_trans (by linarith) hr.1
  have hrle : r ≤ 3 * a / 2 := hr.2.le
  have hscale : r⁻¹ ^ 2 ≤ (2 / a) ^ 2 := by
    have hri : r⁻¹ ≤ (a / 2)⁻¹ := by
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hr.1.le
    have hri0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hrpos.le
    have hai0 : 0 ≤ (a / 2)⁻¹ := inv_nonneg.mpr (by positivity)
    calc
      r⁻¹ ^ 2 ≤ (a / 2)⁻¹ ^ 2 := (sq_le_sq₀ hri0 hai0).mpr hri
      _ = (2 / a) ^ 2 := by field_simp [ha.ne']
  have hden : 1 + s ^ 2 ≤ (1 + (3 * a / 2) ^ 2) * (1 + (r⁻¹ * s) ^ 2) := by
    have hsq : r ^ 2 ≤ (3 * a / 2) ^ 2 :=
      (sq_le_sq₀ hrpos.le (by positivity)).mpr hrle
    have hleft : s ^ 2 ≤ (3 * a / 2) ^ 2 * (r⁻¹ * s) ^ 2 := by
      have hpos : 0 < r ^ 2 := sq_pos_of_pos hrpos
      field_simp [hrpos.ne']
      nlinarith [sq_nonneg s]
    nlinarith [sq_nonneg (3 * a / 2), sq_nonneg (r⁻¹ * s)]
  have hdenpos : 0 < 1 + (r⁻¹ * s) ^ 2 := by positivity
  have hden' : (1 + (r⁻¹ * s) ^ 2)⁻¹ ≤
      (1 + (3 * a / 2) ^ 2) * (1 + s ^ 2)⁻¹ := by
    calc
      (1 + (r⁻¹ * s) ^ 2)⁻¹ = 1 / (1 + (r⁻¹ * s) ^ 2) := by rw [one_div]
      _ ≤ (1 + (3 * a / 2) ^ 2) / (1 + s ^ 2) := by
        apply (div_le_div_iff₀ hdenpos (by positivity : 0 < 1 + s ^ 2)).mpr
        nlinarith
      _ = (1 + (3 * a / 2) ^ 2) * (1 + s ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hTau := schwartz_abs_le_inv_one_add_sq tau (r⁻¹ * s)
  have hnonneg : 0 ≤ SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau := by
    positivity
  calc
    |-(r⁻¹ ^ 2) * tau (r⁻¹ * s)| = r⁻¹ ^ 2 * |tau (r⁻¹ * s)| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    _ ≤ r⁻¹ ^ 2 *
        ((SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          (1 + (r⁻¹ * s) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hTau (sq_nonneg _)
    _ ≤ (2 / a) ^ 2 *
        ((SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          (1 + (r⁻¹ * s) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right hscale
        (mul_nonneg hnonneg (inv_nonneg.mpr (by positivity)))
    _ ≤ (2 / a) ^ 2 *
        ((SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          ((1 + (3 * a / 2) ^ 2) * (1 + s ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hden' hnonneg)
        (sq_nonneg _)
    _ = ((2 / a) ^ 2 *
        (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
          (1 + (3 * a / 2) ^ 2)) * (1 + s ^ 2)⁻¹ := by ring
end Auto
