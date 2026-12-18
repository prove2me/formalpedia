-- Prove2me | solution 1 for Formalism.L2.Top3.real_place_second_layer_conditions_of_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:56.927638+00:00
-- url     : https://prove2.me/submissions/5f57d559-0a0e-4f20-9974-f54ef9bad549

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_8a.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwAllF
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Definitions.hex_4b.hex_3c.Def_Formalism_SharpRestriction_Divisibility_SmallFirstModulusBelowScale
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_f8.hex_cf.Def_Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Definitions.hex_ed.hex_6b.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoinP
import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_56.hex_0c.Def_Formalism_LocalToGlobal_GroupLattices_ServiceOfTiedSelection
import Definitions.hex_b0.hex_b7.Def_Formalism_LocalToGlobal_Divisibility_RowsOfTiedSubspacesEq
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_57.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinkowskiQ
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
open Formalism Formalism.L2 Formalism.L2.Top3
namespace Formalism.L2.Top3
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (s : Formalism.L2.TSelF Fm)
    (hχ : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x) (h : s.1 ≤ x), x0 ≤ x → ∀ (i : Fm.Ix x) u, ChiFin0 ((s.2 x hx h i).T.cols.forms u)) :
    RealPlaceSecondLayerConditions Fm := by
  obtain ⟨x0, hχ⟩ := hχ
  refine ⟨max (max x0 s.1) (Fm.x1 + 1), fun x hx i => ?_⟩
  have h1 : Fm.x1 < x := by have := le_trans (le_max_right _ _) hx; linarith
  have hs : s.1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  exact ⟨(s.2 x h1 hs i).T.theta.real, (s.2 x h1 hs i).T.cols, fun u => hχ x h1 hs h0 i u⟩
end Formalism.L2.Top3
