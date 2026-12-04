-- Prove2me | solution 1 for GlobalTheory.Reg.compSplit_and_genValInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:22.208571+00:00
-- url     : https://prove2.me/submissions/0824b385-5644-45f1-a9ea-3329aa2c8ce9

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_5b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspRestrictComp
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_5b.hex_2f.Thm_GlobalTheory_Reg_exists_cusp_restrict_comp
import Theorems.hex_3c.hex_45.Thm_GlobalTheory_Reg_sec_eq_zero_of_generic_values
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Reg
namespace GlobalTheory.Reg
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j), ∀ hG : GenFrEx (T.Q.Xo j) T.Q.c, CompSplitSt h j hG ∧ GenValInjSt h j hG := by
  intro D T h j hj hG
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas _ _ _ _ (T.Q.Xo j) T.Q.c
  refine ⟨fun Z w g => ?_, fun w g h0 => ?_⟩
  · have hg := cutR_le T.C j w g.2
    obtain ⟨g', hg', h1, h2⟩ := exists_cusp_restrict_comp _ _ _ _ (T.Q.Xo j) T.Q.c hL hG (hA hG) D.R.r
      (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (fun σ hσ => h.unf j hj σ hσ) Z (wtA w) w.n _ hg
    have hm : g' ∈ cutR T.C j w := by
      rw [cutR_eq T.C hj]; exact hg'
    exact ⟨⟨g', hm⟩, h1, h2⟩
  · exact Subtype.ext (sec_eq_zero_of_generic_values _ _ _ _ (T.Q.Xo j) T.Q.c hL hG (hA hG) (wtA w) w.n _
      (cusp_le_sec _ _ _ _ _ (cutR_le T.C j w g.2)) h0)
end GlobalTheory.Reg
