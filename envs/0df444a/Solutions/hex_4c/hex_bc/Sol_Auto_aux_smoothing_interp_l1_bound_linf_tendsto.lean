-- Prove2me | solution 1 for Auto.aux_smoothing_interp_l1_bound_linf_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:01.858542+00:00
-- url     : https://prove2.me/submissions/0ada80b0-a9a6-41c2-a79e-ef83fab6051d

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_5a.hex_3f.Thm_Auto_aux_eLpNorm_le_of_l1_linf_bounds


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → ℝ → ℝ) (A : ℝ≥0∞)
    (hAfin : A ≠ ∞)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (e i))
    (hOne : ∀ᶠ i in l, eLpNorm (e i) 1 volume ≤ A)
    (hTop : Tendsto (fun i => eLpNorm (e i) ∞ volume) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (e i) 2 volume) l (nhds 0) := by
  have hTopHalf : Tendsto (fun i => (eLpNorm (e i) ∞ volume) ^ ((2 : ℝ)⁻¹))
      l (nhds 0) := by
    simpa using hTop.ennrpow_const ((2 : ℝ)⁻¹)
  have hAfinite : A ^ ((2 : ℝ)⁻¹) ≠ ∞ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hAfin
  have hRight : Tendsto (fun i => A ^ ((2 : ℝ)⁻¹) *
      (eLpNorm (e i) ∞ volume) ^ ((2 : ℝ)⁻¹)) l (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hTopHalf (Or.inr hAfinite)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ≥0∞)) l (nhds 0)) hRight
  · filter_upwards [] with i
    exact bot_le
  · filter_upwards [hMeas, hOne] with i hiMeas hiOne
    have h := Auto.aux_eLpNorm_le_of_l1_linf_bounds hiMeas (q := (2 : ℝ)) (by norm_num)
      hiOne (le_refl _)
    have hhalf : 1 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf] at h
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [htwo] at h
    exact h
end Auto
