-- Prove2me | solution 1 for UnitaryProducts.contDiffOn_walkLogResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:57.84666+00:00
-- url     : https://prove2.me/submissions/6cb3948e-b3a7-4f2c-9c27-1533228aef11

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
    (hV : ContDiffOn ℝ 2 V S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ V p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp contDiffOn_fst (fun p hp ↦ hp.1)
  have hh : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ 1 + p.2 • (V p.1 - 1))
      (S ×ˢ Icc (0 : ℝ) 1) :=
    contDiffOn_const.add (contDiffOn_snd.smul (hv.sub contDiffOn_const))
  intro p hp
  obtain ⟨v, hv⟩ := hu p.1 hp.1 p.2 hp.2
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) v
  rw [hv] at hi
  exact hi.comp_contDiffWithinAt p (hh p hp)
end UnitaryProducts
