-- Prove2me | solution 1 for ExoticMean.positive_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:35.202407+00:00
-- url     : https://prove2.me/submissions/00a8440d-e7a4-44c5-9524-1badf74f046d

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_3b.hex_38.Thm_ExoticMean_linfty_norm_le
public import Theorems.hex_2d.hex_14.Thm_ExoticMean_linfty_ae_norm_le
public import Theorems.hex_c4.hex_46.Thm_ExoticMean_one_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution (m : LinftyPer →L[ℝ] ℝ)
    (hm : ‖m‖ ≤ 1) (h1 : m one = 1) : Positive m.toLinearMap := by
  intro f hf
  have hnorm : ‖‖f‖ • one - f‖ ≤ ‖f‖ := by
    apply linfty_norm_le (‖f‖ • one - f).val (norm_nonneg f)
    filter_upwards [hf, linfty_ae_norm_le f.val, one_ae,
      Lp.coeFn_smul ‖f‖ one.val,
      Lp.coeFn_sub (‖f‖ • one.val) f.val] with r hfr hbr h1r hsmul hsub
    change ‖(‖f‖ • one.val - f.val) r‖ ≤ ‖f‖
    simp only [Pi.sub_apply] at hsub
    simp only [Pi.smul_apply] at hsmul
    rw [hsub, hsmul, h1r]
    simp only [smul_eq_mul, mul_one, Real.norm_eq_abs] at *
    change |f.val r| ≤ ‖f‖ at hbr
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hbr).2], by linarith⟩
  have hmap : m (‖f‖ • one - f) = ‖f‖ - m f := by
    rw [map_sub, map_smul, h1]
    simp
  have hbound : ‖m (‖f‖ • one - f)‖ ≤ ‖f‖ :=
    (m.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      (by simpa using hnorm))
  rw [hmap, Real.norm_eq_abs] at hbound
  have h := (abs_le.mp hbound).2
  change 0 ≤ m f
  linarith
end ExoticMean
