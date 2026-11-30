-- Prove2me | solution 1 for GlobalTheory.Reg.locStructSt_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:38.109185+00:00
-- url     : https://prove2.me/submissions/aade5bc0-97be-4860-a27a-75108f9afd73

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_Reg_UnitBall_locStruct_of
import Theorems.hex_59.hex_09.Thm_Formalism_L2_Pj_birAt_of
import Theorems.hex_e5.hex_4f.Thm_Formalism_L2_Pj_formsEvR_inc
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_FlagDim_fnFG_fnTrdeg_record
import Theorems.hex_12.hex_1d.Thm_GlobalTheory_T_generic_section_points_inequivalent_valuations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Reg
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)), CurveHyp h j hj hG ka wL wF G S g0 → GenValInjSt h j hG → CompSplitSt h j hG → BIRSt h j hj hG G → Formalism.L2.Pj.LocStructSt (E := extAll h j hj) (hM := intAtExt_extAll h j hj) G la := by
  intro D T h j hj hG hT ka wL wF G S g0 la hH hI hC hB
  exact UnitBall.locStruct_of (X := recPJ h j hj) (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (G := G) (la := la)
    (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z) (fun Z => formsEvR j hG hT Z)
    (fun Z u F => evC hG Z ((F : (recB h.toLawsCore).Cusp j u) : T.R j))
    (fun Z u F => formsEvR_inc h j hj hG hT Z u F)
    (GlobalTheory.FlagDim.fnFG_fnTrdeg_record D T.Q h.pins.2.2.2 j hj).2
    (GlobalTheory.T.generic_section_points_inequivalent_valuations D T h j hj hG hT ka wL wF G S g0 la hH hI hC hB)
    (fun Z => birAt_of h j hj hG hT G hB Z) hC
end GlobalTheory.Reg
