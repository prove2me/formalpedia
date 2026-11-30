-- Prove2me | solution 1 for Auto.caseOneScales_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:33.923426+00:00
-- url     : https://prove2.me/submissions/58356bcb-72a2-4bee-9347-5f685de4e135

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_52.hex_9d.Thm_Auto_caseOneSlotNat_spaced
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
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (caseOneScales γ ι i b m r) := by
  unfold caseOneScales
  exact smul_mem_A (caseOneSlotNat_spaced γ ι i b r) (pow_pos (by norm_num) _)
end Auto
