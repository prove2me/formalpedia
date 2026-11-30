-- Prove2me | solution 1 for GlobalTheory.FrobInt.frobenius_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:02.623433+00:00
-- url     : https://prove2.me/submissions/8d8b3f33-d1a1-4ef3-91d9-b9e216757f75

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_39.hex_0a.Thm_GlobalTheory_FrobInt_valuationRing_tilt
import Theorems.hex_ed.hex_8b.Thm_GlobalTheory_FrobInt_integral_of_frobenius
import Theorems.hex_51.hex_d3.Thm_GlobalTheory_FrobInt_perfectRing_Cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
namespace GlobalTheory.FrobInt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (p q : Type) [Fintype p] [Fintype q]
    (Z : Matrix p q (WCb l)) (S : Matrix p p (Ainf l)) (S' : Matrix q q (Ainf l))
    (Y : Matrix p q (Ainf l)),
    Z.map (frobW l) = S.map (inclW l) * Z * S'.map (inclW l) + Y.map (inclW l) →
    ∀ a b, Z a b ∈ Set.range (inclW l) := by
  intro l _ p q _ _ Z S S' Y h a b
  have := valuationRing_tilt l
  have := perfectRing_Cb l
  exact integral_of_frobenius S S' Z Y h a b
end GlobalTheory.FrobInt
