-- Prove2me | solution 1 for GlobalTheory.FlatCore.flatDegreeSt_of_prismaticDieudonne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T07:13:49.28964+00:00
-- url     : https://prove2.me/submissions/8675b119-f6e8-4fe8-b790-3ae123916ee3

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_4d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhereStatement
import Definitions.hex_07.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeOfSteps
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdealStatement
import Definitions.hex_c7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealFromPlaceShiftStatement
import Definitions.hex_fb.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HtValAtNonempty
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDegreeCmLogPeriodStatement
import Definitions.hex_c2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateConstantEverywhereStatement
import Definitions.hex_06.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateShiftCmStatement
import Definitions.hex_cd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceShiftStOfPublished
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeFromPrismatic
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_FlatCore_Fin_finConst_main
import Theorems.hex_49.hex_37.Thm_GlobalTheory_FlatCore_flatDegree_of_steps
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_T_archimedean_existence_everywhere
import Theorems.hex_50.hex_57.Thm_GlobalTheory_T_cm_different_from_ideal
import Theorems.hex_23.hex_67.Thm_GlobalTheory_T_frame_degree_cm_log_period
import Theorems.hex_56.hex_cc.Thm_GlobalTheory_T_hodge_tate_constant_everywhere
import Theorems.hex_1a.hex_20.Thm_GlobalTheory_T_hodge_tate_shift_cm
import Theorems.hex_9e.hex_cb.Thm_GlobalTheory_T_ideal_from_place_shift
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_placeShiftSt_of_scholzeWeinstein
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
open GlobalTheory GlobalTheory.FlatCore
namespace GlobalTheory.FlatCore
theorem _root_.solution :
    GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.CanonicalExtensionRankOne →
      GlobalTheory.Published.DeRhamCanonicalExtension → GlobalTheory.Published.PrismaticDieudonneHodge → FlatDegreeSt := by
  intro hSW hP2 hQ2 hQ3 hPD
  intro E _ _ _ H hH _ χ hχ Dw l Xo c r U x hL
  have hPS : GlobalTheory.FlatCM.PlaceShiftSt := GlobalTheory.placeShiftSt_of_scholzeWeinstein hP2 hSW
  have hCM : CMDiffSt := GlobalTheory.T.cm_different_from_ideal (GlobalTheory.T.ideal_from_place_shift hPS)
  have hArch : ArchEx U x := GlobalTheory.T.archimedean_existence_everywhere E H Dw l Xo c r U x hL
  have hHT : HTConst U x := GlobalTheory.T.hodge_tate_constant_everywhere hP2 hQ2 hQ3 hPD E H Dw l Xo c r U x hL
  have hSh : HTShift Xo c := GlobalTheory.T.hodge_tate_shift_cm hP2 hPS E H hH Dw l Xo c
  have hFin : FinConst U x := GlobalTheory.FlatCore.Fin.finConst_main E H Dw l Xo c r U x hL hSh hHT
  have hFr : FrameDeg U x (GlobalTheory.CM.logOm E χ).re := GlobalTheory.T.frame_degree_cm_log_period hCM E H hH χ hχ Dw l Xo c r U x hL
  exact GlobalTheory.FlatCore.flatDegree_of_steps E H Dw l Xo c r U x hL _ hArch hFin hFr
end GlobalTheory.FlatCore
