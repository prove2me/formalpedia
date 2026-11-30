-- Prove2me | solution 1 for GlobalTheory.Published.quadraticClassFieldTheory_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:20:19.758127+00:00
-- url     : https://prove2.me/submissions/45eb5ff8-2691-4fbb-8866-a241356d45c2

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_5c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexTwoOfFiniteReal
import Definitions.hex_e5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEverywhereNormDivOfEtaProdEqOne
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Definitions.hex_91.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAlmostNormEtaProdEqNegOne
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Theorems.hex_ca.hex_bb.Thm_GlobalTheory_QuadSymbol_exactSequence
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_QuadSymbol_localCharacters
import Theorems.hex_fb.hex_ab.Thm_GlobalTheory_QuadSymbol_normTheorem
import Theorems.hex_cd.hex_66.Thm_GlobalTheory_QuadSymbol_productFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Published
open GlobalTheory.QuadSymbol
namespace GlobalTheory.Published
theorem _root_.solution : QuadraticClassFieldTheory :=
  ⟨fun K L _ _ _ _ _ _ =>
    ⟨localCharacters K L, normTheorem K L, exactSequence K L, productFormula K L⟩,
   fun F E K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => baseChange F E K L h⟩
end GlobalTheory.Published
