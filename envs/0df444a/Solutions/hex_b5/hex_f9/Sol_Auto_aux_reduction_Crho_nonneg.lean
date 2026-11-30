-- Prove2me | solution 1 for Auto.aux_reduction_Crho_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:42.024503+00:00
-- url     : https://prove2.me/submissions/3fe95dfc-2024-48da-9152-78fca1ed040d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_be.hex_36.Thm_Auto_aux_rho_cmean_nonneg
public import Theorems.hex_ac.hex_db.Thm_Auto_aux_rho_cfour_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution : 0 ≤ C_rhoKernelsReduction := by
  unfold C_rhoKernelsReduction
  exact mul_nonneg (by positivity)
    (add_nonneg (aux_rho_cmean_nonneg 2) (aux_rho_cfour_nonneg 2))
end Auto
