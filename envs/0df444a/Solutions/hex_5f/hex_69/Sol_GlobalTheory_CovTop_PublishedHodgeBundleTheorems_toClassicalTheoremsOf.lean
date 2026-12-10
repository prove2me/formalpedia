-- Prove2me | solution 1 for GlobalTheory.CovTop.PublishedHodgeBundleTheorems.toClassicalTheoremsOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:08:11.563677+00:00
-- url     : https://prove2.me/submissions/4f24494d-8950-44d2-9007-fac214cc25bf

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Theorems.hex_eb.hex_e3.Thm_GlobalTheory_CovTop_PublishedHodgeBundleTheorems_p18
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b8.hex_fa.Thm_GlobalTheory_CovTop_Hypotheses2_p18
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
namespace PublishedHodgeBundleTheorems
theorem _root_.solution (h : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems) (hM : GlobalTheory.Published.GoodChernWeil → GlobalTheory.Published.MumfordProportionality) : _root_.GlobalTheory.CovTop.Hypotheses'' := by
  have hM' := hM h.p16
  refine ⟨h.p1, h.p2, h.p3, h.p4, h.p5, h.p8, h.p12, h.p13, h.p14, ?_,
    h.p18, h.p19, h.p20, h.p22, h.p23, h.p25, h.p26⟩
  first
    | exact h.p16
    | exact hM'
end PublishedHodgeBundleTheorems
end GlobalTheory.CovTop
