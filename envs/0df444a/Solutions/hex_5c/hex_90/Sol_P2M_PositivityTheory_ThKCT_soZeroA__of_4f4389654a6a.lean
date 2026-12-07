-- Prove2me | solution 1 for P2M_PositivityTheory_ThKCT_soZeroA__of_4f4389654a6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:29.402754+00:00
-- url     : https://prove2.me/submissions/e02b7f74-bd27-4c87-876f-30111c2e3e7b

import Definitions.hex_8a.hex_ee.Def_Development_WeilBound_ThetaLifts_SmallCones_FormSwapZero
import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_65.hex_15.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZero
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_6d.hex_b6.Thm_GlobalTheory_ConstRatio_RatIn_inv
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_IdemSupport_ev_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_02.hex_78.Thm_PositivityTheory_ThKCT_Ker_PolT_uniq
import Theorems.hex_85.hex_47.Thm_PositivityTheory_ThKCT_Ker_comp_ne
import Theorems.hex_78.hex_61.Thm_PositivityTheory_ThKCT_Ker_incM_one
import Theorems.hex_54.hex_9c.Thm_PositivityTheory_ThKCT_Ker_isEv_comp
import Theorems.hex_3b.hex_b4.Thm_PositivityTheory_ThKCT_Ker_isEv_sumA
import Theorems.hex_d0.hex_0b.Thm_PositivityTheory_ThKCT_Ker_pg_herm
import Theorems.hex_95.hex_86.Thm_PositivityTheory_ThKCT_Ker_pg_skew
import Theorems.hex_c1.hex_fe.Thm_PositivityTheory_ThKCT_Ker_polA
import Theorems.hex_c3.hex_60.Thm_PositivityTheory_ThKCT_Ker_polX
import Theorems.hex_fa.hex_7b.Thm_PositivityTheory_ThKCT_Ker_skew_det
import Theorems.hex_77.hex_8f.Thm_PositivityTheory_ThKCT_Ker_vv_mul_r
import Theorems.hex_36.hex_6c.Thm_PositivityTheory_ThKCT_So_ev_zero
import Theorems.hex_50.hex_cb.Thm_PositivityTheory_ThKCT_So_x_ne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open NumberField Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.ThK PositivityTheory.ThKG So Ker
namespace PositivityTheory.ThKCT
theorem _root_.solution (hL : LinEx) (hX : MixX) (hE : ThetaExp) (hU : EvUniq) : SoZeroA' := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ H H' j₀ j₁ i₀ i₁ r s r' s' M M₀ hH hH' hB hXh hW hM hM₀ M₁ hM₁
    ⟨χX, χW, om₁, om₀, r₁, s₁, r₀, s₀, r₂, s₂, hP₁, hP₀⟩ e₀ e he₀ he Ψ hΨ hso
  obtain ⟨eX, heX⟩ := (hX F E σ B n d₁ X W₁ M₁ χX χW om₁ r₁ s₁ r₂ s₂ hP₁ n₁ X₁ H j₀ j₁ M₀ om₀ r₀ s₀ hH hP₀).1
  have pg := pg_herm hB hH hXh
  have pg' := pg_skew hB hH' hW
  have hne := comp_ne (polX (W := W₁) pg (skew_det hP₁.skew)) hE hB hM hM₁ hM₀ he₀ heX
  have hc := isEv_comp (K := isoA H H') hB.std hM hM₁ hM₀ he₀ heX hne (by
    rintro u (h | ⟨z, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨z, rfl⟩, by rw [incM_one, Matrix.one_mul, vv_mul_r]⟩)
  rw [Matrix.one_mul, Matrix.mul_one] at hc
  obtain ⟨c, -, h⟩ := (polA pg pg').uniq hU hB hM hM₀ (isEv_sumA hB.std pg' hc) (isEv_sumA hB.std pg' he)
  rw [h Ψ hΨ, LinearMap.comp_apply, ev_zero hL hB hP₁.herm hP₁.skew hM₁ _ eX (x_ne hH) (fun z => heX.inv _ ⟨z, rfl⟩) _ hso, smul_zero]
end PositivityTheory.ThKCT
