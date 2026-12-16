-- Prove2me | solution 1 for GlobalTheory.IntCuspLat.fullLat_of_lawsM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:27.604674+00:00
-- url     : https://prove2.me/submissions/4a5cbfc6-d860-4590-a997-77ad797b67ec

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgLatOfOfLowerBound
import Definitions.hex_03.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfShortRule
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfSpan
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_IntCuspLat_fullLat_of
import Theorems.hex_0b.hex_71.Thm_GlobalTheory_IntCuspLat_exists_smul_nonneg
import Theorems.hex_38.hex_c8.Thm_Formalism_L2_PjFree_IsNormOn_of_goodOf
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_57.hex_6c.Thm_Formalism_L2_PjFree_isNormOn_supC
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_Pj_IsNormOn_of_goodOf
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_3c.hex_7a.Thm_Formalism_L2_Pj_isNormOn_supC
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_a2.hex_03.Thm_GlobalTheory_IntCuspLat_exists_lowerBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IntCuspLat
namespace GlobalTheory.IntCuspLat
theorem _root_.solution (D : D7) (T : Core D) (h : LawsM T) (j : ℕ) (hj : InR D j)
    (hG : ∀ k k', ((T.U j T.σ₀).X k).Gm = ((T.U j T.σ₀).X k').Gm ∧ ((T.U j T.σ₀).X k).ξ0 = ((T.U j T.σ₀).X k').ξ0)
    (w : WeightFamilies.Wt D j) (hn : w.n ≠ 0) :
    Formalism.IndefR.FWT.FullLat (T.C j w) (T.Vs j) fun la => isVal_valSet la := by
  have : FiniteDimensional T.Q.c.F (T.C j w) := h.cuspFD j hj _ _ (dom_wtA w)
  obtain ⟨B, hB⟩ := exists_lowerBound D T h j hj w
  exact fullLat_of _ _ (T.Ns j w)
    (fun σ => (isNormOn_supC _ (h.supDef j hj) (dom_wtA w) (goodEmb_goodOf _ σ)).of_goodOf) B hB
    (exists_smul_nonneg D T h j hj hG _ _ (dom_wtA w) hn)
end GlobalTheory.IntCuspLat
