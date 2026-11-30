-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_assemble
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:13:38.981231+00:00
-- url     : https://prove2.me/submissions/fc95a230-e80e-43e1-bd99-b3e4a2c6a4c4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_91.hex_6e.Thm_Auto_aux_fourScaleGaussian_memW0_add

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (rho varrho0 varrho1 varrho2 : ℝ → ℂ)
    (A B : ℝ) (hB : 0 ≤ B) (sMinus sPlus : ℝ → ℝ)
    (hsMinus : ∀ x : ℝ, 0 ≤ sMinus x)
    (hdecomp : ∀ x : ℝ, rho x = (varrho0 x + varrho1 x) + varrho2 x)
    (h0mem : MemW0 varrho0) (h1mem : MemW0 varrho1) (h2mem : MemW0 varrho2)
    (h0 : ∀ x : ℝ, ‖varrho0 x‖ ≤ A * sMinus x)
    (h1 : ∀ x : ℝ, ‖varrho1 x‖ ≤ A * sPlus x)
    (h2 : ∀ x : ℝ, ‖varrho2 x‖ ≤ B * sPlus x) :
    MemW0 rho ∧ ∀ x : ℝ, ‖rho x‖ ≤ (A + B) * (sMinus x + sPlus x) := by
  have hrho : rho = fun x => (varrho0 x + varrho1 x) + varrho2 x := funext hdecomp
  constructor
  · rw [hrho]
    exact aux_fourScaleGaussian_memW0_add _ _
      (aux_fourScaleGaussian_memW0_add _ _ h0mem h1mem) h2mem
  · intro x
    rw [hdecomp x]
    calc
      ‖(varrho0 x + varrho1 x) + varrho2 x‖ ≤
          ‖varrho0 x + varrho1 x‖ + ‖varrho2 x‖ := norm_add_le _ _
      _ ≤ (‖varrho0 x‖ + ‖varrho1 x‖) + ‖varrho2 x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (A * sMinus x + A * sPlus x) + B * sPlus x :=
        add_le_add (add_le_add (h0 x) (h1 x)) (h2 x)
      _ = (A + B) * (sMinus x + sPlus x) - B * sMinus x := by ring
      _ ≤ (A + B) * (sMinus x + sPlus x) :=
        sub_le_self _ (mul_nonneg hB (hsMinus x))
end Auto
