-- Prove2me | solution 1 for GlobalTheory.ToricDenomCheck.isConj_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:48.580718+00:00
-- url     : https://prove2.me/submissions/537af8b2-d466-4347-bdde-c79ea44129d4

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotExistsExponentConditionCard
import Theorems.hex_a4.hex_8f.Thm_P2M_GlobalTheory_ToricDenomCheck_conj_conj__e21545b35171

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.ToricDenomCheck
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.ToricDenomCheck
theorem _root_.solution {R : Ranks} {H : Host R} {P P' : HeightOneSpectrum (𝓞 H.E)} (h : IsConjPl H P P') : IsConjPl H P' P :=
  fun x y hy => (h y x (by rw [hy, conj_conj'])).symm
end GlobalTheory.ToricDenomCheck
