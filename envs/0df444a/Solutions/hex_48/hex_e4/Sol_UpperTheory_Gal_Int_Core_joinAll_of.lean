-- Prove2me | solution 1 for UpperTheory.Gal.Int.Core.joinAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:27:58.269209+00:00
-- url     : https://prove2.me/submissions/0de475e6-d474-42db-bc74-4fc495d24073

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_3a.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtQIffRowQ
import Definitions.hex_54.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitAtOfDegOne
import Definitions.hex_29.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_JoinAll
import Theorems.hex_dc.hex_db.Thm_UpperTheory_Gal_Int_Core_goodGuard_usPl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_2b.hex_eb.Thm_UpperTheory_Gal_TP_allCoreQ_of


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
theorem _root_.solution (h1 : OneUs) (hS : SubtractQ) : JoinAll := by
  intro hT hU E Ω _ _ _ _ _ _ l _ ι hF hI d hd hsq n hn
  exact allCoreQ_of hS hT E Ω l ι hF hI _ (goodGuard_usPl h1 E Ω l d hd) (fun m hm => hU m hm E Ω l ι hF d hd hsq) n hn
end UpperTheory.Gal.Int.Core
