-- Prove2me | solution 1 for UpperTheory.Lit.functionalsSeparate_of_input
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:48:04.222482+00:00
-- url     : https://prove2.me/submissions/6b956856-2888-43c9-a631-e3c719418264

import Mathlib
import Definitions.hex_99.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPeriod
import Definitions.hex_6d.hex_b8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_Separate
import Definitions.hex_b1.hex_53.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FunctionalsSeparateFromRealInput
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FlatOmegaSeries_Collapse_weak
import Theorems.hex_3f.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_SmallPrimeSharpAt_weak
import Theorems.hex_df.hex_4a.Thm_GlobalTheory_RowArrow_rowStep
import Theorems.hex_94.hex_da.Thm_GlobalTheory_SeeSaw_PerSumProof_conv
import Theorems.hex_2f.hex_9b.Thm_GlobalTheory_T_basic_models_of_functoriality
import Theorems.hex_46.hex_f8.Thm_GlobalTheory_T_bessel_period_nonvanishing_ascent_of_depth_data
import Theorems.hex_e5.hex_ad.Thm_GlobalTheory_T_dependence_fixed
import Theorems.hex_fe.hex_56.Thm_GlobalTheory_T_firstRowTower_multiplicitySpaces_of_arrow
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_T_goodRows_principalLevel_are_rows
import Theorems.hex_08.hex_de.Thm_GlobalTheory_T_largeScaleSizes_imply_gapConditions
import Theorems.hex_08.hex_40.Thm_GlobalTheory_T_level_induction_from_pairs
import Theorems.hex_2f.hex_67.Thm_GlobalTheory_T_level_models_of_functoriality
import Theorems.hex_63.hex_f0.Thm_GlobalTheory_T_level_tower_convergence
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_T_level_tower_rapid_decay
import Theorems.hex_c3.hex_4a.Thm_GlobalTheory_T_pair_existence_of_functoriality
import Theorems.hex_50.hex_41.Thm_GlobalTheory_T_rowSeparation_by_realFunctionals_of_chain_steps
import Theorems.hex_94.hex_08.Thm_GlobalTheory_T_theta_surjective_definite_level
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
import Theorems.hex_97.hex_1a.Thm_PI_KoszulExact_weak
import Theorems.hex_2d.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_conv
import Theorems.hex_f4.hex_e4.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_conv
import Theorems.hex_88.hex_69.Thm_UpperTheory_Lit_Branch_periodNe_of_eigen
import Theorems.hex_1c.hex_50.Thm_UpperTheory_Lit_separate_of_steps_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution
    (P : GlobalTheory.FunPr.Hypotheses₂) (hHowe : GlobalTheory.Hk3.HoweUnram)
    (hSW : GlobalTheory.Published.SiegelWeilUnitaryConvergent)
    (realIn : Branch.RealInputE) :
    GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate := by
  have rowModels := GlobalTheory.T.level_models_of_functoriality P
  have rowStep := GlobalTheory.T.level_induction_from_pairs P (GlobalTheory.T.pair_existence_of_functoriality P) rowModels
  have rowTower := GlobalTheory.T.firstRowTower_multiplicitySpaces_of_arrow rowModels rowStep
  have conv := GlobalTheory.T.level_tower_convergence P rowTower
  have per := Branch.periodNe_of_eigen P.harishChandraModules P.casselmanWallach P.cuspRapidDecay realIn
  have onto := GlobalTheory.T.theta_surjective_definite_level P P.harishChandraFinite P.cuspRapidDecay P.discreteSeriesCover
    P.harishChandraModules P.casselmanWallach hHowe P.weilRepresentationUnitaryPair
    P.weilSiegelFormulaUnitary hSW P.doublingMethod P.unramifiedDoublingGL
  have weak := GlobalTheory.T.rowSeparation_by_realFunctionals_of_chain_steps GlobalTheory.T.largeScaleSizes_imply_gapConditions (GlobalTheory.T.basic_models_of_functoriality P) (GlobalTheory.T.level_tower_rapid_decay P rowTower) per onto
    (GlobalTheory.T.bessel_period_nonvanishing_ascent_of_depth_data GlobalTheory.T.dependence_fixed)
  exact separate_of_steps_gap P rowTower GlobalTheory.T.largeScaleSizes_imply_gapConditions GlobalTheory.T.goodRows_principalLevel_are_rows conv weak
end UpperTheory.Lit
