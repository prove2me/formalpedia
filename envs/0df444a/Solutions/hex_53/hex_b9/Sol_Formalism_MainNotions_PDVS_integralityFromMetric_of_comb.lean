-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.integralityFromMetric_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:20.925967+00:00
-- url     : https://prove2.me/submissions/e15d919c-7839-413d-85cd-4b7132e59b65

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
variable {D : D7}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (X : ThetaX D) (A : TH.ProvA) (hC : Comb1 X) : IntegralityFromMetric X A := by
  intro hA P hP μ hμ
  obtain ⟨ha, hb, hc, hd⟩ := hA
  refine And.intro ?_ ?_
  · intro j hj Φ F hF hcu
    exact hc P hP μ hμ j hj (fun τ => (ha.1 P.t _ _ _ _ (hC P hP j hj τ).1).2.1) Φ F hF hcu
  · intro j hj i hi1 hi2 Φ F hF
    by_contra hne
    obtain ⟨τ, MM, f, hf, hf0⟩ := hd P hP μ hμ j hj i hi1 hi2 Φ F hF hne
    obtain ⟨hD, hN, hq, hqp, -⟩ := hC P hP j hj τ
    exact hf0 (hb.1 P.t _ _ _ _ hD (Or.inl hN) i hi1 (hi2.trans hqp) (hi2.trans_eq hq.symm) MM f hf)
end Formalism.MainNotions.PDVS
