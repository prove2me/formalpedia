-- Prove2me | solution 1 for Auto.aux_aToLambda.schwartzMap_memW0_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:19:53.799622+00:00
-- url     : https://prove2.me/submissions/64b37d36-3568-4ff4-a8cc-e980053006ec

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_ef.hex_51.Thm_Auto_SchwartzMap_memW0
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (phi : SchwartzMap ℝ ℝ) : Auto.MemW0 phi := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let Phi : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e phi
  have hPhi : Auto.MemW0 Phi := Auto.SchwartzMap.memW0 Phi
  have hraw := aux_memW0_comp_continuousLinearEquiv hPhi e.symm
  convert hraw using 1
  funext x
  change phi x = phi (e (e.symm x))
  rw [e.apply_symm_apply]
end Auto.aux_aToLambda
