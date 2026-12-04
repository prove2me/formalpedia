-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.objEx_and_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:34.144222+00:00
-- url     : https://prove2.me/submissions/e94df2c1-6b77-477b-8377-9baafdc80a94

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution (Q : PtProp) {δ : ℝ} (hδ : 0 < δ) :
    ObjEx Q ↔ ObjEx (Q.and ((EpsLe δ).and fun _ _ _ X _ _ _ _ _ => CanonInst X)) := by
  refine ⟨fun ⟨ε0, h0, h⟩ => ⟨min ε0 δ, lt_min h0 hδ, fun eps C8 C5 c6 Cb h1 h2 h3 h4 => ?_⟩,
    fun ⟨ε0, h0, h⟩ => ⟨ε0, h0, fun eps C8 C5 c6 Cb h1 h2 h3 h4 => ?_⟩⟩
  on_goal 1 => obtain ⟨K0, h⟩ := h eps C8 C5 c6 Cb h1 (h2.trans (min_le_left _ _)) h3 h4
  on_goal 2 => obtain ⟨K0, h⟩ := h eps C8 C5 c6 Cb h1 h2 h3 h4
  all_goals
    refine ⟨K0, fun C hC h8 hL => ?_⟩
    obtain ⟨c1, h⟩ := h C hC h8 hL
    refine ⟨c1, fun cD hcD => ?_⟩
    obtain ⟨c2, h⟩ := h cD hcD
    refine ⟨c2, fun ch hch => ?_⟩
    obtain ⟨Cdg, x0, h⟩ := h ch hch
    refine ⟨Cdg, x0, fun s R H q0 a b M c u0 hs hx hR hT hH hw hM hc hu => ?_⟩
    obtain ⟨p, a1, a2, a3, a4, a5, a6, a7⟩ := h s R H q0 a b M c u0 hs hx hR hT hH hw hM hc hu
  · refine ⟨p, a1, a2, a3, a4, a5, ⟨a6, ?_, a5⟩, a7⟩
    show p.L.sc.eps ≤ δ
    rw [a1, hs]
    exact h2.trans (min_le_right _ _)
  · exact ⟨p, a1, a2, a3, a4, a5, a6.1, a7⟩
end GlobalTheory.ObjExCompare
