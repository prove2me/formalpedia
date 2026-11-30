-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.sw_12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:27.028571+00:00
-- url     : https://prove2.me/submissions/fd8459a9-fa75-455c-b4c7-60b33490f915

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (R : Loc3 D X) (ha : adm3a D X R) (hb : adm3b D X R)
    (A B : TH.HSp D) (χ χ' : X.Chr) (t' : ℕ) (h : Range3 A B t') (hs : R.spl A B χ χ')
    (hc : Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∨ A.rank < t') : SWat (R.rf A B χ χ') t' := by
  rcases hc with h0 | hlt
  · exact ha A B χ χ' t' h hs h0
  · exact hb A B χ χ' t' h hs hlt
end Formalism.MainNotions.PDVS
