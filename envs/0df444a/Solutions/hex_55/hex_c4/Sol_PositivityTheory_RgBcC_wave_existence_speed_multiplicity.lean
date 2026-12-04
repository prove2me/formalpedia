-- Prove2me | solution 1 for PositivityTheory.RgBcC.wave_existence_speed_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:35.797204+00:00
-- url     : https://prove2.me/submissions/bf3e82bf-2caa-42df-9f01-dffe4b4d1774

import Definitions.hex_79.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularityStatement
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroupStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_2f.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniquenessStatement
import Definitions.hex_87.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePropagationSpeedHoldsStatement
import Definitions.hex_86.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_AsmKerOne
import Definitions.hex_dd.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistenceStatement
import Definitions.hex_8f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistenceStatement
import Definitions.hex_13.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AsmMultMain
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Theorems.hex_7f.hex_78.Thm_GlobalTheory_CompanionTheory_WaveMult_asmMult_main
import Theorems.hex_11.hex_3c.Thm_GlobalTheory_T_algebra_estimate_for_regularity
import Theorems.hex_6f.hex_cc.Thm_GlobalTheory_T_finite_propagation_speed_holds
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_T_general_linear_group_unimodular
import Theorems.hex_c2.hex_b7.Thm_GlobalTheory_T_length_function_facts_hold
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_T_right_derivative_calculus_holds
import Theorems.hex_fe.hex_87.Thm_GlobalTheory_T_sobolev_inequality_on_group
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_T_wave_kernel_existence
import Theorems.hex_20.hex_e9.Thm_GlobalTheory_T_wave_kernel_uniqueness
import Theorems.hex_b3.hex_2d.Thm_GlobalTheory_T_wave_solution_existence
import Theorems.hex_f3.hex_45.Thm_PositivityTheory_RgBcC_Fc_asmCpt
import Theorems.hex_64.hex_a0.Thm_PositivityTheory_RgBcC_Fc_asmKerOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
namespace PositivityTheory.RgBcC
theorem _root_.solution : WaveEx ∧ WaveSpeed ∧ KerEx ∧ MultAlg := by
  have hL : LgFacts := GlobalTheory.T.length_function_facts_hold
  have hU : Unimod := GlobalTheory.T.general_linear_group_unimodular
  have hS : SobG := GlobalTheory.T.sobolev_inequality_on_group
  have hR : RCalc := GlobalTheory.T.right_derivative_calculus_holds
  have hKU : KerUniq := GlobalTheory.T.wave_kernel_uniqueness
  have hA : AlgEst := GlobalTheory.T.algebra_estimate_for_regularity
  have hsp : WaveSpeed := GlobalTheory.T.finite_propagation_speed_holds hL hU hR
  have hcpt : WaveCpt := Fc.asmCpt hL hU hR hS
  have hex : WaveEx := GlobalTheory.T.wave_solution_existence hL hR hsp hcpt
  have hk1 : KerOne := Fc.asmKerOne hL hU hR hS hA hsp
  exact ⟨hex, hsp, GlobalTheory.T.wave_kernel_existence hL hR hsp hex hKU hk1,
    GlobalTheory.CompanionTheory.WaveMult.asmMult_main hL hU hR hsp hex hKU hk1⟩
end PositivityTheory.RgBcC
