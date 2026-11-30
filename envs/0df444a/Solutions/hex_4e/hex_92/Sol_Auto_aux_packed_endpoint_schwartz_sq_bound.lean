-- Prove2me | solution 1 for Auto.aux_packed_endpoint_schwartz_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:25:22.262392+00:00
-- url     : https://prove2.me/submissions/27e2db54-7415-49ba-ad69-9a0d940840bf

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
public import Theorems.hex_19.hex_ac.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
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
namespace Auto
theorem _root_.solution
    {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ j, 0 < t j)
    (π : Equiv.Perm (Fin n))
    [∀ i, Fact (1 ≤ mainEndpointExponent n (π i))]
    (B : ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (mainEndpointExponent n (π i))
        (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))))
    (hpacked : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℂ,
      eLpNorm ((B (fun i ↦ (f i).toLp (mainEndpointExponent n (π i)) volume) :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
          ((Measure.count : Measure (Fin J)).prod volume) ^ 2 =
        complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x))
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    ∀ f : Fin n → SchwartzMap (rteRealVector n) ℂ,
      ‖B (fun i ↦ (f i).toLp (mainEndpointExponent n (π i)) volume)‖ ^ 2 ≤
        (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
          ∏ i, ‖(f i).toLp (mainEndpointExponent n (π i)) volume‖ ^ 2 := by
  have hC : 0 < C_interpolated_real_variable_estimate n := by
    unfold C_interpolated_real_variable_estimate
    positivity
  have hG : 0 < jumpGrowth n J := by
    unfold jumpGrowth
    apply Real.rpow_pos_of_pos
    exact_mod_cast hJ
  intro f
  have henergy := aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
    hn t htpos π f hreal
  have hprod_top : ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 ≠ ∞ := by
    apply ENNReal.prod_ne_top
    intro i _
    exact ENNReal.pow_ne_top ((f i).memLp _ volume).eLpNorm_ne_top
  have hrhs_top :
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top <;> exact ENNReal.ofReal_ne_top
    · exact hprod_top
  have hto := ENNReal.toReal_mono hrhs_top henergy
  have hleft :
      ‖B (fun i ↦ (f i).toLp (mainEndpointExponent n (π i)) volume)‖ ^ 2 =
        (complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x)).toReal := by
    have h := congrArg ENNReal.toReal (hpacked f)
    simpa only [ENNReal.toReal_pow, Lp.norm_def] using h
  have hright :
      (ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2).toReal =
        (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
          ∏ i, ‖(f i).toLp (mainEndpointExponent n (π i)) volume‖ ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC.le, ENNReal.toReal_ofReal hG.le,
      ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow, ← SchwartzMap.norm_toLp]
  calc
    ‖B (fun i ↦ (f i).toLp (mainEndpointExponent n (π i)) volume)‖ ^ 2 =
        (complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x)).toReal := hleft
    _ ≤ _ := hto
    _ = _ := hright
end Auto
