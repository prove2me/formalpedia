-- Prove2me | solution 1 for SeveralComplexVariables.hasFDerivAt_update_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:57:34.318528+00:00
-- url     : https://prove2.me/submissions/ec6a6c99-bb4a-415f-b674-7720c3d71b53

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {f : (ι → ℂ) → F} (z : ι → ℂ) (i : ι) (w : ℂ)
    (hf : DifferentiableAt ℝ f (update z i w)) :
    HasFDerivAt (fun v => f (update z i v))
      ((fderiv ℝ f (update z i w)).comp
        ((ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i).restrictScalars ℝ)) w := by
  have hs : HasFDerivAt (update z i)
      ((ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i).restrictScalars ℝ) w := by
    convert! (hasDerivAt_update z i w).hasFDerivAt.restrictScalars ℝ using 1
    ext v j
    simp [Pi.single_apply, smul_eq_mul]
  exact hf.hasFDerivAt.comp w hs
end SeveralComplexVariables
