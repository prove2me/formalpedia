-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:57:12.231898+00:00
-- url     : https://prove2.me/submissions/7aa20320-dc21-4ea6-a131-0b5d2c1242e7

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Continuous (windowBasedBumpFunctions.thetaTilde b) := by
  let F : ℝ → ℝ := fun x => ∫ z : ℝ in 0..x, b.phi0 z
  have hF : Continuous F := b.phi0.integrable.continuous_primitive 0
  have hcomp : Continuous (fun x : ℝ => F (x / 2)) := by fun_prop
  rw [show windowBasedBumpFunctions.thetaTilde b =
      fun x : ℝ => F x - F (x / 2) by
        funext x
        exact aux_thetaPrimitive_tilde_eq_primitive_difference b x]
  exact hF.sub hcomp
end Auto
