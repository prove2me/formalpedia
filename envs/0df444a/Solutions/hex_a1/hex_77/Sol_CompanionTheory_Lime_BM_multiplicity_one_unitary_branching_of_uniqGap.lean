-- Prove2me | solution 1 for CompanionTheory.Lime.BM.multiplicity_one_unitary_branching_of_uniqGap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:32.686902+00:00
-- url     : https://prove2.me/submissions/df332e95-5134-4657-b021-f905b9db7048

import Definitions.hex_13.hex_73.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdmOneOfSteps
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Definitions.hex_2a.hex_eb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AIsL
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
import Theorems.hex_a5.hex_79.Thm_CompanionTheory_Lime_BM_aIsL
import Theorems.hex_fe.hex_d8.Thm_Formalism_L2_SG_LitS_psi_eq_psiGen
import Theorems.hex_37.hex_a8.Thm_Formalism_L2_SG_Pf_WuDec_gapOK_of_big
import Theorems.hex_19.hex_b8.Thm_Formalism_L2_SG_Pf_WuDec_lowGap_of_gapHyp
import Theorems.hex_a1.hex_94.Thm_Formalism_MainNotions_BridgeCS3d_isBesselMapSm_iff
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_a0.hex_bd.Thm_Formalism_MainNotions_S_Pv_AIsL_aIsL
import Theorems.hex_1a.hex_e1.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_inWb_of_zero
import Theorems.hex_66.hex_af.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_psiS_scale_ne
import Theorems.hex_ad.hex_ec.Thm_Formalism_MainNotions_epsilon_signature_eq
import Theorems.hex_1c.hex_80.Thm_Formalism_MainNotions_gap_at_least_of_low_gap
import Theorems.hex_09.hex_8b.Thm_Formalism_MainNotions_lambda_highest_weight_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants
namespace CompanionTheory.Lime.BM
theorem _root_.solution (hJ : UniqGap) (D : D7) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) : LocalBesselAndTopKernel.MultiplicityOneUnitaryBranching D := by
  intro τ u H _ _ σ Wp _ _ π z B1 B2 hσ hπ hz hT hB1 hB2 _ _ _ _
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hl : IsHCParam (lamSH D.R (D.hc τ)) := Inh.obj_isHCParam_lamSH D.R (D.hc τ)
  have hga := gap_at_least_of_low_gap D.R.k D.R.rS (v48 D τ) (b48 D τ) _ hk (by rw [lambda_highest_weight_eq]; exact hl.1)
    (Formalism.L2.SG.Pf.WuDec.lowGap_of_gapHyp D hG τ)
  rw [lambda_highest_weight_eq, epsilon_signature_eq] at hga
  have hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS (16 * (D.R.r : ℝ) ^ 19) := by
    have := Formalism.L2.SG.Pf.WuDec.gapOK_of_big D.R.k D.R.rS hk (by rw [Formalism.L2.SG.Pf.WuDec.dimS D]; exact hG.1)
    rwa [Formalism.L2.SG.Pf.WuDec.dimS D] at this
  by_cases h1 : ∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) σ, B1 v = 0
  · exact Or.inl h1
  · push Not at h1
    unfold psiS at hB1 hB2
    rw [Formalism.L2.SG.LitS.psi_eq_psiGen] at hB1 hB2
    exact Or.inr (aIsL hJ hga hok hl hσ (SchurRelationsDiscreteSeries.inWb_of_zero z hz) hT (fun _ => SchurRelationsDiscreteSeries.psiS_scale_ne D) hπ
      ((BridgeCS3d.isBesselMapSm_iff z _ σ π B2).1 hB2) ((BridgeCS3d.isBesselMapSm_iff z _ σ π B1).1 hB1) h1)
end CompanionTheory.Lime.BM
