-- Prove2me | solution 1 for GlobalTheory.rowsPos_typeP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:01.863489+00:00
-- url     : https://prove2.me/submissions/37b46363-d4c4-4f85-96ea-fa41174736d6

import Mathlib
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypOfUniqGap
import Definitions.hex_77.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMultiplicityOneLargeGapAndWhittakerBesselStatement
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TypePOfLargeGapDiscreteSeriesBesselStatement
import Definitions.hex_02.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsPosTypeP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_64.Thm_GlobalTheory_GapIn_hyp_of_uniqGap
import Theorems.hex_ae.hex_4f.Thm_GlobalTheory_T_bessel_multiplicity_one_large_gap_and_whittaker_bessel
import Theorems.hex_3e.hex_13.Thm_GlobalTheory_T_typeBound_of_largeGap_discreteSeries_bessel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.L2.SG.RowsPos.TypeP :=
  GlobalTheory.T.typeBound_of_largeGap_discreteSeries_bessel (GlobalTheory.GapIn.hyp_of_uniqGap GlobalTheory.T.bessel_multiplicity_one_large_gap_and_whittaker_bessel.1) GlobalTheory.T.bessel_multiplicity_one_large_gap_and_whittaker_bessel.2
end GlobalTheory
