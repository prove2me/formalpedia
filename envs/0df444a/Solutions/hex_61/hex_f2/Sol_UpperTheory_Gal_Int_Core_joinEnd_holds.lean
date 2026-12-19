-- Prove2me | solution 1 for UpperTheory.Gal.Int.Core.joinEnd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:42:31.568692+00:00
-- url     : https://prove2.me/submissions/6d602b0e-a4cf-486b-a0bd-5754a45aecaf

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_54.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitAtOfDegOne
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCodimOneStalkDvr
import Definitions.hex_1a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicWeightDefiniteUnitaryAutRep
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeIffLocalComponentSatake
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadLift
import Definitions.hex_32.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_JoinEndHolds
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_51.hex_83.Thm_GlobalTheory_CongEx_eventually_not_mem_l
import Theorems.hex_12.hex_2d.Thm_GlobalTheory_CuspRep_UnrSat_eventually_hasSatGL_locRep
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_DRFil_crys
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_GalCut_InScope_all
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_automorphicFormsFiniteGL
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.V.Af.Bc (res)
open UpperTheory.Gal.Int.Core
open UpperTheory.Gal.TP
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Core
namespace UpperTheory.Gal.Int.Core
theorem _root_.solution : JoinEnd := by
  intro h E Ω _ _ _ _ _ _ l _ ι a ha π hπ
  obtain ⟨r, hc, hs, hr⟩ := h E Ω l ι a ha π hπ.all
  refine ⟨r, ⟨hc, hs, ?_⟩, fun w B hB =>
    ⟨hr w B trivial hB .unr, hr w B trivial hB .dR, hr w B trivial hB .crys, hr w B trivial hB .phi⟩⟩
  filter_upwards [GlobalTheory.CongEx.eventually_not_mem_l E l,
    GlobalTheory.CuspRep.UnrSat.eventually_hasSatGL_locRep GlobalTheory.automorphicFormsFiniteGL E a π] with w hl hB
  obtain ⟨B, hB⟩ := hB
  exact ⟨B, hB, hr w B trivial hB .unr hl⟩
end UpperTheory.Gal.Int.Core
