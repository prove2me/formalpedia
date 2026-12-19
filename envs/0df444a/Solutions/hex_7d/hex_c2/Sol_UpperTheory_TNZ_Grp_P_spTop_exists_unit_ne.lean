-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spTop.exists_unit_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:24:43.074259+00:00
-- url     : https://prove2.me/submissions/79e7cce4-7a62-459d-9ee2-5a3e1c8bf99c

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
import Theorems.hex_14.hex_6d.Thm_UpperTheory_TNZ_Grp_P_spTop_res_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5f.hex_7f.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_res_eq
import Theorems.hex_52.hex_be.Thm_Formalism_L2_NC_res_eq
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_e3.hex_ec.Thm_GlobalTheory_GLp_ParLabel_res_eq
import Theorems.hex_91.hex_97.Thm_GlobalTheory_GLq_Opp_res_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.TNZ.Grp.P_spTop
theorem _root_.solution {μ ν : kˣ →* ℂˣ} (h : res μ ≠ res ν) :
    ∃ u : kˣ, valuation k (u : k) = 1 ∧ μ u ≠ ν u := by
  by_contra hc
  push Not at hc
  exact h (res_eq hc)
end UpperTheory.TNZ.Grp.P_spTop
