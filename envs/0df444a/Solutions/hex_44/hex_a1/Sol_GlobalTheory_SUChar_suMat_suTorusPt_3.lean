-- Prove2me | solution 3 for GlobalTheory.SUChar.suMat_suTorusPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:34:13.958639+00:00
-- url     : https://prove2.me/submissions/ee08de57-1ada-4b05-bb51-cbdeacd0ee9b

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep repVia CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open GlobalTheory.DSSU (SUJ SUset IsParS IsHCS)
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.SUChar
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (θ : Fin n → ℝ) (hθ : ∑ a, θ a = 0) :
    suMat ε (suTorusPt ε θ hθ) = diagonal fun a => Complex.exp (θ a * Complex.I) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold suMat; try unfold suTorusPt; try unfold diagonal; first | rfl | omega | ring | norm_num | simp_all | grind)
