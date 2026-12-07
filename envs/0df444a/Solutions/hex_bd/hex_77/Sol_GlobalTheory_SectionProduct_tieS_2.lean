-- Prove2me | solution 2 for GlobalTheory.SectionProduct.tieS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:18.583621+00:00
-- url     : https://prove2.me/submissions/3eff833c-5aca-4d94-a0d5-a89e0ca885b9

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
import Theorems.hex_ff.hex_ba.Thm_GlobalTheory_SectionProduct_tie_of
import Theorems.hex_21.hex_54.Thm_Formalism_L2_Pj_CompFin_finite_comp
import Theorems.hex_93.hex_39.Thm_Formalism_L2_Pj_CurveModel_isGen
import Theorems.hex_94.hex_d7.Thm_Formalism_L2_Pj_curveInj
import Theorems.hex_c7.hex_33.Thm_Formalism_L2_Pj_hone_of
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_02.hex_ab.Thm_GlobalTheory_Reg_compSplit_record
import Theorems.hex_1d.hex_71.Thm_GlobalTheory_Reg_genValInj_record
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_birational_of_formRatios_full_trdeg
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_T_countQAtSt_generic_section_primes
import Theorems.hex_f1.hex_3b.Thm_GlobalTheory_T_curveModel_exists_all_primes_allPoints
import Theorems.hex_1f.hex_f1.Thm_GlobalTheory_curveLoc_of_countQAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.SectionProduct
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.SectionProduct
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)), CurveHyp h j hj hG ka wL wF G S g0 → InBasis G la → TieSSt h j hj hG hT G la g0 := by
  intro D T h j hj hG ka wL wF G hT S g0 la hH hB
  haveI : Finite (Comp (T.Q.Xo j) T.Q.c) := CompFin.finite_comp _ _
  have hV := GlobalTheory.Reg.genValInj_record D T h j hj hG
  have hC := GlobalTheory.Reg.compSplit_record D T h j hj hG
  obtain ⟨M⟩ := GlobalTheory.T.curveModel_exists_all_primes_allPoints D T h j hj hG hT hV hC
    (fun ka wL wF G => (GlobalTheory.T.birational_of_formRatios_full_trdeg D T h j hj hG ka wL wF G).2) hG ka wL wF G la S g0 hH.1 hH.2.1 hH.2.2.1 hH.2.2.2
  exact tie_of (recPlus h j hj) G la (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z) (fun Z => formsEvR j hG hT Z) g0
    (curveInj h j hj hG hT hV G la) (hone_of h j hj hG hT hC ka wL wF G S g0 la hH)
    (GlobalTheory.curveLoc_of_countQAt D T h j hj hG hT (GlobalTheory.T.countQAtSt_generic_section_primes D T h j hj hG hT) ka wL wF G S g0 la hH) M.isGen hB
end GlobalTheory.SectionProduct
