-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.leviPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:30:25.859137+00:00
-- url     : https://prove2.me/submissions/5e8af94c-ce99-4e6c-94ea-a9c693d918e1

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_b6.hex_f0.Thm_PositivityTheory_ThKEnd_Grp_Par_conj
import Theorems.hex_ac.hex_c7.Thm_PositivityTheory_ThKEnd_Grp_mem_unip
import Theorems.hex_44.hex_74.Thm_PositivityTheory_ThKEnd_Grp_isFr_plane
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e6.hex_12.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_levi
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution : LeviPlane := by
  intro F E _ _ _ _ _ σ h d d₁ W W₁ H hJ hH
  refine ⟨fun t h₁ => ?_, fun t h₁ m hm u hu => ?_⟩
  · obtain ⟨m, m', e1, e2, e3, e4, e5⟩ := ((isFr_plane h hJ hH).map (inclR (F := F) (AF F)) (c' := (cA σ : AE F E →+* AE F E))
      fun _ => rfl).levi (cA_cA h) t.mul_inv h₁.1.mul_inv h₁.2
    obtain ⟨p, rfl⟩ := exists_UA e1 e2
    exact ⟨p, e3, e4, e5⟩
  · rw [mem_unip h (Or.inr hJ) hH] at hu ⊢
    exact hu.conj hm.1
end PositivityTheory.ThKEnd.Grp
