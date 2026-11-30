-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.fp3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:28.891707+00:00
-- url     : https://prove2.me/submissions/e99ff942-dd6f-4380-8181-8e4047592df3

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
theorem _root_.solution (L : LevelData A r) {a b c : A} (ha : a ∈ L.fns) (hb : b ∈ L.fns) (hc : c ∈ L.fns) : FP L (a * b * c)  := by
  intro w hw
  exact ((show Commute w a from hw a ha).mul_right (hw b hb)).mul_right (hw c hc)

