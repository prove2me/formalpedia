-- Prove2me | solution 2 for GlobalTheory.TwV.DelA.transpC_map_eval
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:17:14.883381+00:00
-- url     : https://prove2.me/submissions/9e76f747-95e7-42ed-9db5-0838e6fd95bd

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_78.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZeroStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedPolynomialComplexPointEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open MvPolynomial
theorem _root_.solution {σ Kc : Type} [CommRing Kc] (ι : ℂ →+* Kc) (x : σ → ℂ) (R : MvPolynomial σ ℂ) :
    eval (fun i => ι (x i)) (map ι R) = ι (eval x R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
