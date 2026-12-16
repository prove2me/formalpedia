-- Prove2me | solution 1 for GlobalTheory.PrimIn.hypotheses3_intro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:12:31.972454+00:00
-- url     : https://prove2.me/submissions/180a02da-6049-48dd-ad86-d221f92c3a95

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_79.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMethodOfEisensteinFactsStatement
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SiegelWeilDoublingAssembly
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_55.hex_91.Thm_Formalism_InvariantFactorPaths_PW_GlRel_sw
import Theorems.hex_1b.hex_0c.Thm_GlobalTheory_T_doubling_method_of_eisenstein_facts
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimIn
namespace GlobalTheory.PrimIn
theorem _root_.solution :
    GlobalTheory.Hk3.HoweUnram → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.HarishChandraFinite →
    GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.CasselmanWallach →
    GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent →
    GlobalTheory.Published.SiegelEisensteinContinuation → GlobalTheory.Published.SiegelEisensteinSimplePole →
    GlobalTheory.Published.UnramifiedDoublingGL → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    GlobalTheory.Published.GreenCuspidal → GlobalTheory.Published.SchurOrthogonalitySquareIntegrable →
    GlobalTheory.PrimIn.Hypotheses3 := by
  intro q1 q2 q3 q4 q5 q6 q7 sw e1 e2 q10 q11 q12 q14
  exact ⟨q1, q2, q3, q4, q5, q6, q7, sw, GlobalTheory.T.doubling_method_of_eisenstein_facts q2 e1 e2, q10, q11, q12,
    GlobalTheory.weilRepresentationUnitaryPair, q14⟩
end GlobalTheory.PrimIn
