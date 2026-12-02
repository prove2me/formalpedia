-- Prove2me | solution 1 for UnitaryProducts.hasDerivWithinAt_walkLogIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:37.968067+00:00
-- url     : https://prove2.me/submissions/549bde19-2e06-42d5-b66d-1837982b4f51

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_02.hex_8a.Thm_UnitaryProducts_walkLogResolvent_mul_sub
public import Theorems.hex_17.hex_cc.Thm_UnitaryProducts_hasDerivWithinAt_walkLogResolvent
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace UnitaryProducts
theorem _root_.solution {V : ℝ → A} {D : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt (fun r ↦ (V r - 1) * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * D * walkLogResolvent (V s) t) S s := by
  let Z := walkLogResolvent (V s) t
  have hmul := walkLogResolvent_mul_sub (V s) t hu
  have hid : 1 - t • ((V s - 1) * Z) = Z := by
    change 1 - t • ((V s - 1) * walkLogResolvent (V s) t) = _
    rw [hmul, sub_sub_cancel]
  have hd := (hV.sub_const 1).mul (hasDerivWithinAt_walkLogResolvent hV hu)
  refine ((hd.congr (fun r _ ↦ rfl) rfl).congr_deriv ?_)
  symm
  change Z * D * Z = D * Z + (V s - 1) * (-t • (Z * D * Z))
  calc
    Z * D * Z = (1 - t • ((V s - 1) * Z)) * D * Z := by rw [hid]
    _ = _ := by
      simp only [add_mul, neg_mul, one_mul, smul_mul_assoc, mul_smul_comm, neg_smul,
        mul_neg,
        mul_assoc, sub_eq_add_neg]
end UnitaryProducts
