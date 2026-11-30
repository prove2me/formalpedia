-- Prove2me | solution 1 for GlobalTheory.T.leibniz_det_frameMatrix_matrixUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:20.424582+00:00
-- url     : https://prove2.me/submissions/5788f642-40c9-422a-b965-c899be59c3bd

import Mathlib
import Definitions.hex_45.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnit
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_2b.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_YOperatorLeibnizRule
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Theorems.hex_ce.hex_13.Thm_GlobalTheory_HatNF_DetLeibniz_det_leibniz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (D : Set (Q.Mx k r)) (a b : Fin (Q.mdim k r 0)) (f : Q.Mx k r → E), Q.SmoothLev k r 0 D f → ∀ g ∈ Q.Glev k r 0 ∩ D, Q.EH k r (Q.posL k r 0 a) (Q.posL k r 0 b) (fun x => (Zhat k r z z' x).det • f x) g = (Zhat k r z z' g).det • Q.EH k r (Q.posL k r 0 a) (Q.posL k r 0 b) f g + (∑ j : Fin (r + 1), fvec k r z' j (Q.posL k r 0 b) * (Zhat k r z z' g).cramer (fun i => herm (Hpk k r) (g.mulVec (bvec (Q.posL k r 0 a))) (fvec k r z i)) j) • f g := by
  first | exact @GlobalTheory.HatNF.DetLeibniz.det_leibniz | exact GlobalTheory.HatNF.DetLeibniz.det_leibniz | (intros; apply GlobalTheory.HatNF.DetLeibniz.det_leibniz <;> assumption)
end _root_.GlobalTheory.T
