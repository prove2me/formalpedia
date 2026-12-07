-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ker.mixAB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:38.190875+00:00
-- url     : https://prove2.me/submissions/7dfdbc8f-447b-47bf-b0ce-88f6155c3d44

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
import Definitions.hex_37.hex_4d.Def_Development_WeilBound_ThetaLifts_SmallCones_MixABOf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_02.hex_78.Thm_PositivityTheory_ThKCT_Ker_PolT_uniq
import Theorems.hex_85.hex_47.Thm_PositivityTheory_ThKCT_Ker_comp_ne
import Theorems.hex_fd.hex_3c.Thm_PositivityTheory_ThKCT_Ker_herm_det
import Theorems.hex_78.hex_61.Thm_PositivityTheory_ThKCT_Ker_incM_one
import Theorems.hex_54.hex_9c.Thm_PositivityTheory_ThKCT_Ker_isEv_comp
import Theorems.hex_3b.hex_b4.Thm_PositivityTheory_ThKCT_Ker_isEv_sumA
import Theorems.hex_4f.hex_4d.Thm_PositivityTheory_ThKCT_Ker_isEv_sumB
import Theorems.hex_d0.hex_0b.Thm_PositivityTheory_ThKCT_Ker_pg_herm
import Theorems.hex_95.hex_86.Thm_PositivityTheory_ThKCT_Ker_pg_skew
import Theorems.hex_ce.hex_64.Thm_PositivityTheory_ThKCT_Ker_pol0
import Theorems.hex_c1.hex_fe.Thm_PositivityTheory_ThKCT_Ker_polA
import Theorems.hex_a3.hex_64.Thm_PositivityTheory_ThKCT_Ker_polB
import Theorems.hex_c3.hex_60.Thm_PositivityTheory_ThKCT_Ker_polX
import Theorems.hex_fa.hex_7b.Thm_PositivityTheory_ThKCT_Ker_skew_det
import Theorems.hex_77.hex_8f.Thm_PositivityTheory_ThKCT_Ker_vv_mul_r
import Theorems.hex_ae.hex_e8.Thm_PositivityTheory_ThKCT_pair_pres
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)
namespace PositivityTheory.ThKCT.Ker
theorem _root_.solution (hW : MixW) (hX : MixX) (hZ : EvZero) (hP : PairEx) (hE : ThetaExp) (hU : EvUniq) : MixAB := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ H H' j₀ j₁ i₀ i₁ r s r' s' M M₀ hH hH' χX χW om om₀ hp hp₀
  have hB := hp.base
  have hψ := hB.std
  have p := pg_herm hB hH hp.herm
  have p' := pg_skew hB hH' hp.skew
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨⟨M₁, g₁⟩, h1⟩ := hP F E σ B hB n d₁ X W₁ _ _ _ _ hp.herm hp₀.skew
    obtain ⟨om₁, hp₁⟩ := h1 χX χW hp.hX hp.hW hp.resX hp₀.resW M₁ g₁
    obtain ⟨⟨e₀, he₀⟩, -⟩ := hZ F E σ B n d X W M χX χW om _ _ _ _ hp d₁ X W₁ H' i₀ i₁ M₁ rfl hH' g₁
    obtain ⟨⟨e₁, he₁⟩, h2⟩ := hX F E σ B n d₁ X W₁ M₁ χX χW om₁ _ _ _ _ hp₁ n₁ X₁ H j₀ j₁ M₀ om₀ _ _ hH hp₀
    have hc := isEv_comp hψ hp.good g₁ hp₀.good he₀ he₁
      (comp_ne (polX p (skew_det hp₀.skew)) hE hB hp.good g₁ hp₀.good he₀ he₁) (K := isoA H H') (by
        rintro u (h | ⟨z, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, ⟨z, rfl⟩, by rw [incM_one, Matrix.one_mul, vv_mul_r]⟩)
    rw [Matrix.one_mul, Matrix.mul_one] at hc
    obtain ⟨c, -, hc⟩ := (polA p p').uniq hU hB hp.good hp₀.good (isEv_sumA hψ p' hc) (isEv_sumA hψ p' he)
    intro t g₁ q hq u hu t' h₁ q' hq' u' hu' Φ hΦ
    rw [hc _ (pair_pres hp _ hΦ), hc _ hΦ, LinearMap.comp_apply, LinearMap.comp_apply,
      hW F E σ B n d X W M χX χW om _ _ _ _ hp d₁ W₁ H' i₀ i₁ M₁ om₁ _ _ hH' hp₁ e₀ he₀ _ t' h₁ q' hq' u' hu' Φ hΦ, map_smul,
      h2 e₁ he₁ h₁ t g₁ q hq u hu _ (he₀.maps Φ hΦ), map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · obtain ⟨⟨M₁, g₁⟩, h1⟩ := hP F E σ B hB n₁ d X₁ W _ _ _ _ hp₀.herm hp.skew
    obtain ⟨om₁, hp₁⟩ := h1 χX χW hp.hX hp.hW hp₀.resX hp.resW M₁ g₁
    obtain ⟨⟨e₀, he₀⟩, h2⟩ := hX F E σ B n d X W M χX χW om _ _ _ _ hp n₁ X₁ H j₀ j₁ M₁ om₁ _ _ hH hp₁
    obtain ⟨⟨e₁, he₁⟩, -⟩ := hZ F E σ B n₁ d X₁ W M₁ χX χW om₁ _ _ _ _ hp₁ d₁ X₁ W₁ H' i₀ i₁ M₀ rfl hH' hp₀.good
    have hc := isEv_comp hψ hp.good g₁ hp₀.good he₀ he₁
      (comp_ne (pol0 (herm_det hp₀.herm) p') hE hB hp.good g₁ hp₀.good he₀ he₁) (K := isoB H H') (by
        rintro u (h | ⟨z, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, ⟨z, rfl⟩, by rw [incM_one, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_vecMulVec]⟩)
    rw [Matrix.one_mul, Matrix.mul_one] at hc
    obtain ⟨c, -, hc⟩ := (polB p p').uniq hU hB hp.good hp₀.good (isEv_sumB hψ p hc) (isEv_sumB hψ p he)
    intro t g₁ q hq u hu t' h₁ q' hq' u' hu' Φ hΦ
    rw [hc _ (pair_pres hp _ hΦ), hc _ hΦ, LinearMap.comp_apply, LinearMap.comp_apply,
      h2 e₀ he₀ _ t g₁ q hq u hu Φ hΦ, map_smul,
      hW F E σ B n₁ d X₁ W M₁ χX χW om₁ _ _ _ _ hp₁ d₁ W₁ H' i₀ i₁ M₀ om₀ _ _ hH' hp₀ e₁ he₁ _ t' h₁ q' hq' u' hu' _ (he₀.maps Φ hΦ),
      map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
end PositivityTheory.ThKCT.Ker
