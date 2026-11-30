-- Prove2me | solution 1 for GlobalTheory.T.lp_char_compatibilities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:11:23.856353+00:00
-- url     : https://prove2.me/submissions/bd450026-9088-4457-89aa-741f5ff4deca

import Mathlib
import Definitions.hex_f4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharCompatibilities
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_d4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharCompatibilitiesStatement
import Theorems.hex_17.hex_aa.Thm_GlobalTheory_WeilDeligne_lpChar_laws_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a b c : WD h) (s : ℝ), (a.lpSum b).lpChar c = (a.lpChar c).lpSum (b.lpChar c) ∧ (a.lpTw s).lpChar c = (a.lpChar c).lpTw s ∧ a.lpChar (c.lpTw s) = (a.lpChar c).lpTw s ∧ (a.lpChar b).lpChar c = a.lpChar (b.lpChar c) ∧ (WD.lpZero h).lpChar c = WD.lpZero h ∧ (c.unr → c.lpDim = 1 → c.frobEig = {1} → a.lpChar c = a) := by
  first | exact @GlobalTheory.WeilDeligne.lpChar_laws_closed | exact GlobalTheory.WeilDeligne.lpChar_laws_closed | (intros; apply GlobalTheory.WeilDeligne.lpChar_laws_closed <;> assumption)
end _root_.GlobalTheory.T
