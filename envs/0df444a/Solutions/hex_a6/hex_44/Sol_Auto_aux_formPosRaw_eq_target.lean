-- Prove2me | solution 1 for Auto.aux_formPosRaw_eq_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:42.530383+00:00
-- url     : https://prove2.me/submissions/afce686a-2570-40fc-a469-47f1bf4efc8e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_92.hex_05.Thm_Auto_aux_formPosFiber_add_coordinateSum
public import Theorems.hex_d0.hex_18.Thm_Auto_aux_formPos_mToK_one
public import Theorems.hex_09.hex_6f.Thm_Auto_aux_formPos_prism_product
public import Theorems.hex_e7.hex_6e.Thm_Auto_aux_baseReorderOne_apply
public import Theorems.hex_0e.hex_53.Thm_Auto_aux_coordinateSum_finOne


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    aux_formPosRaw d Psi F p =
      aux_formPosTarget d Psi F (aux_formPosShear d (aux_baseReorderOne (d + 1) p)) := by
  unfold aux_formPosRaw aux_formPosTarget
  rw [aux_formPos_mToK_one, aux_formPos_prism_product]
  rw [aux_baseReorderOne_apply]
  dsimp [aux_formPosShear]
  rw [aux_formPosFiber_add_coordinateSum d F p.2 (p.1.2 0)]
  rw [aux_formPosFiber_add_coordinateSum d F p.2 (p.1.1 0)]
  rw [aux_coordinateSum_finOne]
  ring_nf
end Auto
