-- Prove2me | solution 1 for Auto.gaussDominationCase2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:13:09.111009+00:00
-- url     : https://prove2.me/submissions/39a9fe85-8f89-45e9-833f-6c4d10b553ae

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_92.hex_12.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_gaussDominationCase2

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (hnegative : ι.1.1 < 0) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase2 := by
  exact aux_caseTwo.ScratchCase2Cohesive.scratch_gaussDominationCase2
    γ hkn i ι hnegative _hvertical
end Auto
