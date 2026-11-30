-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.T_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:58:39.914718+00:00
-- url     : https://prove2.me/submissions/e2fe87f0-2643-4c5c-9ca6-d607f39c1b6c

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_f7.hex_b0.Thm_GlobalTheory_CompanionTheory_GelC_kap_eq
import Theorems.hex_51.hex_c6.Thm_GlobalTheory_CompanionTheory_GelC_T_add
import Theorems.hex_30.hex_01.Thm_GlobalTheory_CompanionTheory_GelC_T_rsmul
import Theorems.hex_e2.hex_48.Thm_GlobalTheory_CompanionTheory_GelC_T_I
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (s : Bool) (c : ℂ) (Z : Mat n) : (T s (c • Z) : Module.End ℂ (Sm n V)) = kap s c • T s Z := by
  have hZ : c • Z = c.re • Z + c.im • (Complex.I • Z) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hZ, T_add, T_rsmul, T_rsmul, T_I, kap_eq]
  module
end GlobalTheory.CompanionTheory.GelC
