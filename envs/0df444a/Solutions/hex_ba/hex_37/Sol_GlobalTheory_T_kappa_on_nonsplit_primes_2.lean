-- Prove2me | solution 2 for GlobalTheory.T.kappa_on_nonsplit_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:34.758511+00:00
-- url     : https://prove2.me/submissions/9a6f3e28-4e5a-45fa-9209-662d6c6cf7df

import Mathlib
import Definitions.hex_70.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaOnNonsplitPrimes
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_c9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaOnNonsplitPrimesStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_67.hex_a1.Thm_GlobalTheory_ThLoc_kappaNonSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, KappaOn (fun D p => ¬ SplitK D p) D := by
  first | exact @GlobalTheory.ThLoc.kappaNonSplit | exact GlobalTheory.ThLoc.kappaNonSplit | (intros; apply GlobalTheory.ThLoc.kappaNonSplit <;> assumption)
end _root_.GlobalTheory.T
