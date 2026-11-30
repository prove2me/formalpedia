-- Prove2me | solution 1 for Auto.endpointEnergy_smul_tuple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:09:34.611376+00:00
-- url     : https://prove2.me/submissions/34756cbb-1cca-484b-88cc-03620ebbdfd4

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
public import Theorems.hex_22.hex_84.Thm_Auto_twistedAverageAtScale_smul_tuple

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (J : ℕ) (t : Fin (J + 1) → ℝ)
    (χ : ℝ → ℝ) (a : Fin n → ℝ) (f : Fin n → rteRealVector n → ℝ) :
    endpointEnergy J t χ (fun i x ↦ a i * f i x) =
      ‖∏ i, a i‖ₑ ^ 2 * endpointEnergy J t χ f := by
  unfold endpointEnergy
  let c : ℝ := ∏ i, a i
  calc
    ∑ j : Fin J, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
            (fun i y ↦ a i * f i y) x -
          Auto.rteTwistedAverageAtScale (t j.castSucc) χ
            (fun i y ↦ a i * f i y) x)
        2 volume ^ 2 =
        ∑ j : Fin J, ‖c‖ₑ ^ 2 * eLpNorm
          (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
            Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x)
          2 volume ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      have hfun :
          (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ
              (fun i y ↦ a i * f i y) x -
            Auto.rteTwistedAverageAtScale (t j.castSucc) χ
              (fun i y ↦ a i * f i y) x) =
          (fun x ↦ c *
            (Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
              Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x)) := by
        funext x
        rw [twistedAverageAtScale_smul_tuple, twistedAverageAtScale_smul_tuple]
        ring
      rw [hfun]
      change eLpNorm (c • _) 2 volume ^ 2 = _
      rw [eLpNorm_const_smul, mul_pow]
    _ = ‖c‖ₑ ^ 2 * ∑ j : Fin J, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
          Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x)
        2 volume ^ 2 := by rw [Finset.mul_sum]
    _ = ‖∏ i, a i‖ₑ ^ 2 * ∑ j : Fin J, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
          Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x)
        2 volume ^ 2 := by rfl
end Auto
