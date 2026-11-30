-- Prove2me | solution 1 for Auto.RawStability.aux_complexTwistedAverage_ae_eq_zero_of_component_ae_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:12:52.490489+00:00
-- url     : https://prove2.me/submissions/084ce901-e3df-48e0-a69f-17b7e389f372

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.RawStability
namespace Auto.RawStability
theorem _root_.solution
    {n : ℕ} (h : ℝ → ℝ) (hh : Integrable h volume)
    (h_nonneg : ∀ s, 0 ≤ h s)
    (f : Fin n → rteRealVector n → ℂ) (i : Fin n)
    (hfi : f i =ᵐ[volume] 0) :
    complexTwistedAverage h f =ᵐ[volume] 0 := by
  let g : Fin n → rteRealVector n → ℂ := fun j => if j = i then 0 else f j
  have hfg (j : Fin n) : f j =ᵐ[volume] g j := by
    by_cases hj : j = i
    · subst j
      simpa [g] using hfi
    · simp [g, hj]
  have hcongr := aux_complexTwistedAverage_congr_ae h hh h_nonneg f g hfg
  have hzero : complexTwistedAverage h g = 0 := by
    funext x
    unfold complexTwistedAverage
    apply integral_eq_zero_of_ae
    filter_upwards [] with s
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [g]
  simpa [hzero] using hcongr
end Auto.RawStability
