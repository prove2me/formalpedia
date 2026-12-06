-- Prove2me | solution 2 for GlobalTheory.Theta0MeanLeC.theta0MeanLeC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:25:02.909612+00:00
-- url     : https://prove2.me/submissions/4acd2091-cd5e-4a25-bf64-ca83c1a9a077

import Mathlib
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_35.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaZeroMeanLogNormConjugatesOfWeberStatement
import Definitions.hex_38.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticePeriodEtaObj
import Definitions.hex_fd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaWeberStatement
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaZeroMeanLogLeConstMul
import Theorems.hex_a7.hex_98.Thm_GlobalTheory_LatticePeriodEtaObj_latticePeriodEta_obj
import Theorems.hex_26.hex_86.Thm_GlobalTheory_T_thetaZero_mean_log_norm_conjugates_of_weber
import Theorems.hex_82.hex_a3.Thm_GlobalTheory_ThetaWeberObj_thetaWeberStatement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.Theta0MeanLeC
namespace GlobalTheory.Theta0MeanLeC
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Formalism.BasicNotions.D7, GlobalTheory.IndefiniteRowSideFullHecke.SignedLogMeans.MeanLeC C D :=
  (GlobalTheory.T.thetaZero_mean_log_norm_conjugates_of_weber GlobalTheory.LatticePeriodEtaObj.latticePeriodEta_obj GlobalTheory.ThetaWeberObj.thetaWeberStatement).1.2.2
end GlobalTheory.Theta0MeanLeC
