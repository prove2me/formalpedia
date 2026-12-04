-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.finX_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:57.042799+00:00
-- url     : https://prove2.me/submissions/3b93226c-9418-437c-85a6-3acce18b2bc6

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_11.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXHolds
import Theorems.hex_0d.hex_7c.Thm_Formalism_L2_SG_Pf_FinXP_greal_holds
import Theorems.hex_f2.hex_1f.Thm_Formalism_L2_SG_Pf_FinXP_phLoc_int_of_gap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_cc.Thm_Formalism_L2_SG_Closed_FoldOKC_holds
import Theorems.hex_59.hex_c7.Thm_Formalism_L2_SG_Closed_InHHC_holds
import Theorems.hex_cb.hex_b0.Thm_Formalism_L2_SG_Closed_VolPosC_holds
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_a3.hex_cf.Thm_Formalism_L2_SG_Pf_FinXP_fibFin_holds
import Theorems.hex_08.hex_a2.Thm_Formalism_L2_SG_Pf_FinXP_pairIndep_of
import Theorems.hex_42.hex_0a.Thm_Formalism_L2_SG_Pf_RowDictPf_finiteDimensional_HHX_of_hypotheses
import Theorems.hex_dd.hex_61.Thm_Formalism_L2_SG_Pf_RowDictPf_schur_orthogonality_discrete_series
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_SG_Pf_finX_of_neat
import Theorems.hex_f2.hex_35.Thm_Formalism_L2_SG_Pf_neatKu_full
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc]
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (hWu : Formalism.L2.SG.Pf.WuDecayOfGap) (hRF : Formalism.L2.SG.RowsDef.RowsFinDim) (hFL : Formalism.L2.SG.Pf.FinLeviC)
    (hK : IotaKer) :
    Formalism.L2.SG.PoincareAmplitudeLowerBounds.FinXC := by
  intro D T hg
  obtain ⟨hWD, hph⟩ := hWu D hg T.X
  have hK2 := Formalism.L2.SG.Closed.level_subgroup_properties T.X
  have hfold : ∀ u, Formalism.L2.SG.WuDecay.FoldOK T.X u T.Y.hK := fun u =>
    Formalism.L2.SG.Closed.FoldOKC_holds hFL D T.X T.Y u hK2 hWD
  exact finX_of_neat T.Y (fun u => Formalism.L2.SG.Pf.neatKu_full D T.X T.Y u)
    (fun u => Formalism.L2.SG.Closed.InHHC_holds D T.X T.Y u hph (hfold u))
    (Formalism.L2.SG.Pf.RowDictPf.finiteDimensional_HHX_of_hypotheses T.X hRF Formalism.L2.SG.Pf.RowDictPf.schur_orthogonality_discrete_series
      (fun v => phLoc_int_of_gap T.X hg v _))
    (fun u u' t => fibFin_holds D T.X T.Y u u' t)
    (fun u u' s₁ s₂ s₁' s₂' h1 h2 h3 h4 => pairIndep_of hK D T.X T.Y u u' s₁ s₂ s₁' s₂' h1 h2 h3 h4)
    (greal_holds T.Y) Formalism.L2.SG.Closed.VolPosC_holds
end Formalism.L2.SG.Pf.FinXP
