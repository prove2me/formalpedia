-- Prove2me | solution 1 for GlobalTheory.DepthRule.depth_le_scaled_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:34:34.483643+00:00
-- url     : https://prove2.me/submissions/5ae03efb-26b8-4bc0-b6b1-88aed08ee990

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7b.hex_0c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algDefStatement
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_75.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_QBound
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaDepthLeScaledRuleValue
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_e1.hex_96.Thm_Formalism_L2_Pj_recPJ_vAt_inc
import Theorems.hex_05.hex_59.Thm_Formalism_L2_Pj_vAtV_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_lastPos_wtA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.DepthRule
namespace GlobalTheory.DepthRule
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j), w.LastPos → ∀ (s : 𝓞 (recB h.toLawsCore).KO), s ≠ 0 → ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtA j la), ∀ f ∈ T.th j w, (recPJ h j hj).depth s w la y ≤ (((vLa la ((s : 𝓞 T.Q.c.F) : T.Q.c.F) : ℤ) : ℝ) : EReal) + vAtV y f := by
  intro D T h j hj w hw s hs la y f hf
  have hc : f ∈ cutR T.C j w := by
    rw [cutR_eq T.C hj]
    exact h.thCusp j hj _ _ (dom_wtA w) (ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.lastPos_wtA h hj _ hw) f hf
  have hsK : ((s : 𝓞 T.Q.c.F) : T.Q.c.F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hs
  let F : (recB h.toLawsCore).Cusp j w := ⟨f, hc⟩
  have hF : F ∈ (recPJ h j hj).thAll w := Submodule.subset_span hf
  have hsF : s • F ∈ (recPJ h j hj).WWc s w := ⟨F, hF, rfl⟩
  refine (iInf₂_le (s • F) hsF).trans (le_of_eq ?_)
  rw [recPJ_vAt_inc h j hj la y w (s • F)]
  have h1 : (s • F).1 = ((s : 𝓞 T.Q.c.F) : T.Q.c.F) • f := rfl
  rw [h1]
  exact vAtV_smul y _ f hsK
end GlobalTheory.DepthRule
