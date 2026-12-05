-- Prove2me | solution 1 for GlobalTheory.T.haarMeasure_besselUnitary_eq_pullback_product
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:56.116227+00:00
-- url     : https://prove2.me/submissions/345d47fe-4169-4dd9-bc0b-7b1cde9c4736

import Mathlib
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProduct
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProductStatement
import Theorems.hex_b6.hex_02.Thm_GlobalTheory_PullHaarW_pullH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB → ∀ u : D.what₂.Word, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ X.muH u Set.univ = c ∧ ∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muH u A = c * Measure.pi (C.muW u) (trI C '' A) := by
  first | exact @GlobalTheory.PullHaarW.pullH | exact GlobalTheory.PullHaarW.pullH | (intros; apply GlobalTheory.PullHaarW.pullH <;> assumption)
