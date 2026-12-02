-- Prove2me | solution 1 for UnitaryProducts.continuousOn_walkLogResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:53.561159+00:00
-- url     : https://prove2.me/submissions/1c89e3e5-ec0f-44a2-99eb-1aec7774914d

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace UnitaryProducts
theorem _root_.solution {V : ℝ → A} {S : Set ℝ}
    (hV : ContinuousOn V S)
    (hu : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V s - 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hh : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + p.2 • (V p.1 - 1))
      (S ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuous_snd.continuousOn.smul (hv.sub continuousOn_const))
  intro p hp
  have hi := (differentiableAt_inverse (𝕜 := ℝ) (hu p.1 hp.1 p.2 hp.2)).continuousAt
  exact hi.comp_continuousWithinAt
    (f := fun q : ℝ × ℝ ↦ 1 + q.2 • (V q.1 - 1)) (hh p hp)
end UnitaryProducts
