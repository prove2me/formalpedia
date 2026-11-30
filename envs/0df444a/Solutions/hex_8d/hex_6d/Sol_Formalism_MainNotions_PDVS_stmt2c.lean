-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.stmt2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:55.991808+00:00
-- url     : https://prove2.me/submissions/df86091c-9945-4456-9e42-2af6b87ef40a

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
variable {D : D7} {X : ThetaX D}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (U : Loc2 D X) : NonvanishingFromUnfolding U := by
  intro h2 hpos hb hc P hP μ hμ j hj φ' Φ' hf hk hty F hF hper
  obtain ⟨hU, hS⟩ := h2 P hP μ hμ
  rcases hper with ⟨hj1, p, s', hne⟩ | ⟨hm, hne⟩
  · obtain ⟨Φ, hΦf, hΦk, s, hs⟩ := hb P hP μ hμ j hj1 φ' Φ' hf hk hty F hF p s' hne
    refine ⟨Φ, hΦf, hΦk, fun G hG => Or.inl ⟨hj, U.posDn P.t j P.t_odd P.t_ge hj1 p, s, ?_⟩⟩
    rw [(hU j hj1 p s Φ φ' F G hG).2]
    exact hs
  · obtain ⟨Φ, hΦf, hΦk, s, hs⟩ := hc P hP μ hμ j hm φ' Φ' hf hk hty F hF hne
    obtain ⟨p⟩ := hpos P j hm
    refine ⟨Φ, hΦf, hΦk, fun G hG => Or.inl ⟨hj, p, s, ?_⟩⟩
    rw [hS j hm p s Φ φ' F G hG]
    exact hs
end Formalism.MainNotions.PDVS
