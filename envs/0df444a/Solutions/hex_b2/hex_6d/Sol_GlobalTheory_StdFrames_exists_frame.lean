-- Prove2me | solution 1 for GlobalTheory.StdFrames.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:00:51.20059+00:00
-- url     : https://prove2.me/submissions/bddec6f3-b5c3-4b44-a872-622b3ff60156

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_3c.hex_90.Thm_GlobalTheory_StdFrames_map_mixGL_one
import Theorems.hex_92.hex_fa.Thm_GlobalTheory_StdFrames_map_mixGL_zero
import Theorems.hex_44.hex_5b.Thm_GlobalTheory_StdFrames_exists_dual
import Theorems.hex_cc.hex_d4.Thm_GlobalTheory_StdFrames_unimod_mix
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_StdFrames_isFrame_lat
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_StdFrames_exists_idem
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_StdFrames_sg_sg
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_StdFrames_natCast_mem_cP
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_StdFrames_cpt_sg_eq_zero
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_99.hex_02.Thm_GlobalTheory_StdFrames_leAt_of_eq
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_StdFrames_lat_le_of_leAt
import Theorems.hex_53.hex_6e.Thm_GlobalTheory_StdFrames_exists_pow_smul
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_StdFrames_isSD_one
import Theorems.hex_f4.hex_c5.Thm_GlobalTheory_StdFrames_unimod_of_isSD
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_StdFrames_dualL_lat
import Theorems.hex_da.hex_0c.Thm_GlobalTheory_StdFrames_cT_gram
import Theorems.hex_72.hex_11.Thm_GlobalTheory_StdFrames_isUnit_gram
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_LevelChoices_coe_crdLat
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution (V : HSp D) {N : ℕ} (hN : 0 < N) (β₀ : GL (Fin V.rank) (Ef D)) (h₀ : crdLat V V.L0 = lat β₀)
    (S S' : Set (Pl D.host.E)) (hS : ∀ Q ∈ S, (N : 𝓞 D.host.E) ∈ Q.asIdeal ∧ cP Q ∉ S)
    (M M₁ : GL (Fin V.rank) (Ef D))
    (hS' : ∀ Q ∈ S', (N : 𝓞 D.host.E) ∉ Q.asIdeal ∧ LeAt Q M₁ β₀ ∧ LeAt Q β₀ M₁) :
    ∃ β Λ, IsSDFrame V β Λ N ∧ (∀ Q ∈ S, loc Q β = loc Q M) ∧ ∀ Q ∈ S', loc Q β = loc Q M₁ := by
  obtain ⟨e, he, heO, he1, he0⟩ := exists_idem S
  obtain ⟨f, hf, -, hf1, hf0⟩ := exists_idem S'
  have he' : sg D e * sg D e = sg D e := by rw [← RingHom.map_mul, he]
  have h0 : e * sg D e = 0 := cpt_ext fun Q => by
    rw [RingHom.map_mul, RingHom.map_zero]
    by_cases hQ : Q ∈ S
    · rw [cpt_sg_eq_zero (he0 _ (hS Q hQ).2), mul_zero]
    · rw [he0 Q hQ, zero_mul]
  obtain ⟨M', h1, h2⟩ := exists_dual (sg D) sg_sg _ (cT_gram V) (isUnit_gram V) M
  have hU := unimod_mix (OA D) (sg D) sg_sg _ he he' h0 heO (Formalism.UG.P.csDual_sig_mem _ heO) M M' β₀ h1 h2
    (unimod_of_isSD (isSD_one h₀))
  have b1 : ∀ Q ∈ S, loc Q (mixGL he M (mixGL he' M' β₀)) = loc Q M := fun Q hQ => map_mixGL_one _ _ _ _ (he1 Q hQ)
  have b2 : ∀ Q : Pl D.host.E, (N : 𝓞 D.host.E) ∉ Q.asIdeal → loc Q (mixGL he M (mixGL he' M' β₀)) = loc Q β₀ :=
    fun Q hQ => (map_mixGL_zero _ _ _ _ (he0 Q fun h => hQ (hS Q h).1)).trans (map_mixGL_zero _ _ _ _
      (cpt_sg_eq_zero (he0 _ fun h => hQ ((natCast_mem_cP Q N).1 (hS _ h).1))))
  generalize mixGL he M (mixGL he' M' β₀) = β₁ at hU b1 b2
  have c1 : ∀ Q ∈ S', loc Q (mixGL hf M₁ β₁) = loc Q M₁ := fun Q hQ => map_mixGL_one _ _ _ _ (hf1 Q hQ)
  have c2 : ∀ Q ∉ S', loc Q (mixGL hf M₁ β₁) = loc Q β₁ := fun Q hQ => map_mixGL_zero _ _ _ _ (hf0 Q hQ)
  generalize mixGL hf M₁ β₁ = β at c1 c2
  have hl : lat β = lat β₁ := by
    refine le_antisymm (lat_le_of_leAt fun Q => ?_) (lat_le_of_leAt fun Q => ?_)
    · by_cases hQ : Q ∈ S'
      · exact (hS' Q hQ).2.1.congr (c1 Q hQ) (b2 Q (hS' Q hQ).1)
      · exact leAt_of_eq (c2 Q hQ)
    · by_cases hQ : Q ∈ S'
      · exact (hS' Q hQ).2.2.congr (b2 Q (hS' Q hQ).1) (c1 Q hQ)
      · exact leAt_of_eq (c2 Q hQ).symm
  obtain ⟨k, hk⟩ := exists_pow_smul (N := N) (b := β₀) (a := β₁) fun Q hQ => leAt_of_eq (b2 Q hQ).symm
  obtain ⟨k', hk'⟩ := exists_pow_smul (N := N) (b := β₁) (a := β₀) fun Q hQ => leAt_of_eq (b2 Q hQ)
  refine ⟨β, lat β₁, ⟨max k k', hl ▸ isFrame_lat β, dualL_lat hU, pow_pos hN _, fun x hx => ?_, fun x hx => ?_⟩,
    fun Q hQ => (c2 Q fun h => (hS' Q h).1 (hS Q hQ).1).trans (b1 Q hQ), c1⟩
  · rw [← GlobalTheory.LevelChoices.coe_crdLat, h₀] at hx
    exact hk _ (le_max_left _ _) x hx
  · rw [← GlobalTheory.LevelChoices.coe_crdLat, h₀]
    exact hk' _ (le_max_right _ _) x hx
end GlobalTheory.StdFrames
