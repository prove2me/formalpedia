-- Prove2me | solution 1 for UpperTheory.V.Cj.H.partH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:51:55.786911+00:00
-- url     : https://prove2.me/submissions/aeb41dd8-c1b9-404c-a6eb-6b724ecca24e

import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_f1.hex_c3.Thm_UpperTheory_V_Cj_partH_of_ss


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.H
namespace UpperTheory.V.Cj.H
theorem _root_.solution (h0 : ExactSub) (h1 : FrameEx) (h2 : OneReal) (h3 : HarmSub) (h4 : HarmSS) (h5 : HodgeEx) (h6 : CharOf)
    (h7 : AutOf) : PartH := by
  refine partH_of_ss h0 fun E _ _ _ a ha Ξ m hm q => ?_
  obtain ⟨n, e, he⟩ := h1 E a
  obtain ⟨r, hr⟩ := h2 E a Ξ
  obtain ⟨M, hM, hT⟩ := h3 E a ha Ξ r m q
  refine ⟨M, hT, fun ω h => ⟨((hM ω).1 h).lev, ((hM ω).1 h).closed⟩, fun ω h => ((hM ω).1 h).aut,
    h4 E a ha Ξ r m q M hM hT, ?_⟩
  rintro α ⟨U, hUo, hUc, hα⟩ hd hs
  obtain ⟨h, p1, p2, p3, p4, p5, p6⟩ := h5 E a ha n e he U hUo hUc Ξ r hr q α hα hd hs
  have hc := h6 E a ha n e he Ξ r m hm q h p1.equiv p2 p3 p4
  exact ⟨h, (hM h).2 ⟨⟨U, hUo, hUc, p1⟩, p2, fun X i => ⟨h7 E a U hUo Ξ m q h p1 X i (hc X i) (p5 X i), hc X i⟩, p4⟩,
    U, hUo, hUc, p6⟩
end UpperTheory.V.Cj.H
