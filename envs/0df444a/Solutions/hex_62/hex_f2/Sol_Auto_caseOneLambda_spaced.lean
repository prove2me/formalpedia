-- Prove2me | solution 1 for Auto.caseOneLambda_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:51:31.237302+00:00
-- url     : https://prove2.me/submissions/4b134113-972f-4334-8c66-05b6e89fd92d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ)
    (i : Fin γ.k) : SpacedSequence (caseOneLambda γ ι i) := by
  unfold caseOneLambda
  exact smul_mem_A (shift_mem_A (γ.scales_spaced i 1) _) (zpow_pos (by norm_num) _)
end Auto
