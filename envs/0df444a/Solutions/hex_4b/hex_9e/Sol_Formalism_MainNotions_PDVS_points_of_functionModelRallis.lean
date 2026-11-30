-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.points_of_functionModelRallis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:52.563449+00:00
-- url     : https://prove2.me/submissions/6c304274-e90e-4546-8e94-6bcd5fc76de4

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
theorem _root_.solution (R : Loc3 D X) (h : FunctionModelRallis D X R) (ht : TripleInnerProductCondition D X R) : PointsLemma D X R := by
  intro A B t' hR
  refine ⟨R.cPair A B, R.cPair_pos A B, ?_⟩
  intro χ χ' hs π S f₁ f₂ φ₁ φ₂ g hV hD hL G₁ hG
  have hD' := hD
  obtain ⟨hg₁, hg₂, -⟩ := hD'
  rw [ht A B χ χ' hs π f₁ f₂ φ₁ φ₂ hg₁ hg₂ G₁ hG, h A B χ χ' t' hR hs π S f₁ f₂ φ₁ φ₂ g hV hD hL]
end Formalism.MainNotions.PDVS
