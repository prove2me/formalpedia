-- Prove2me | solution 1 for UpperTheory.TP.W.latK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:14.395313+00:00
-- url     : https://prove2.me/submissions/baf0ba07-62be-44de-8d05-6bbdb217e7ab

import Definitions.hex_bd.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_InertOfKept
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_61.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_LatK
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_6d.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_near
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_40.hex_ae.Thm_GlobalTheory_AdLat_UnitRoot_sg_sg
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_1e.hex_1f.Thm_GlobalTheory_FinLatF_isHeis_opFF
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_FinLatSplitF_gamFF_rhoFF
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_FinLatUnitF_gamFF_rhoFF
import Theorems.hex_9e.hex_c6.Thm_GlobalTheory_FinWeilO_exists_w
import Theorems.hex_8f.hex_e8.Thm_GlobalTheory_FinWeilO_smooth_theta
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_FinWeil_IsHeis_nsmul_left
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_FinWeil_IsHeis_nsmul_right
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_Frames_ChartCover_near
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_4e.hex_20.Thm_GlobalTheory_InertOfConj_unram
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_69.hex_1c.Thm_GlobalTheory_RealWeilF_actOF_add
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_StdFrames_sg_sg
import Theorems.hex_89.hex_63.Thm_GlobalTheory_T_exists_weil_representation_of_lattice_vacua
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_T_span_heisenberg_translates_of_lattice_vacua_eq_top
import Theorems.hex_60.hex_05.Thm_P2M_PositivityTheory_ThKW_LatC_near__92103d9222ff
import Theorems.hex_19.hex_99.Thm_PositivityTheory_ThKW_LatA_gamFF_rhoFF
import Theorems.hex_de.hex_ac.Thm_PositivityTheory_ThKW_LatB_exists_w
import Theorems.hex_3f.hex_5d.Thm_PositivityTheory_ThKW_LatB_idem_smul_mem
import Theorems.hex_40.hex_f0.Thm_PositivityTheory_ThKW_LatB_sg_sg
import Theorems.hex_ad.hex_49.Thm_PositivityTheory_ThKW_LatB_split_parts
import Theorems.hex_f5.hex_60.Thm_PositivityTheory_ThKW_LatC_continuous_act_right
import Theorems.hex_bb.hex_e2.Thm_PositivityTheory_ThKW_LatC_idx_ne_zero
import Theorems.hex_1c.hex_48.Thm_PositivityTheory_ThKW_LatC_lat_sd
import Theorems.hex_e3.hex_7c.Thm_PositivityTheory_ThKW_LatC_near
import Theorems.hex_83.hex_18.Thm_PositivityTheory_ThKW_LatC_smooth_theta
import Theorems.hex_d9.hex_7d.Thm_PositivityTheory_ThKW_LatC_symplOHF_two
import Theorems.hex_e2.hex_c8.Thm_PositivityTheory_ThKW_lat_den
import Theorems.hex_6a.hex_e9.Thm_PositivityTheory_ThKW_lat_fin
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_6d.hex_32.Thm_UpperTheory_TP_W_normK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
namespace UpperTheory.TP.W
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    UpperTheory.TP.W.GoodK σ B → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      ∀ Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E), GoodLat Λ → RatSD σ JS JT ξ₀ Λ →
      ∀ hc : HeisClosedF σ JS JT ξ₀ B.ψ, ∃ (w : 𝓞 E) (lam : ℕ →* ℂ)
        (Om : GAF σ JS × GAF σ JT →* Module.End ℂ (GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ B.ψ)),
        UpperTheory.TP.W.IsLatRepL σ JS JT ξ₀ B.ψ hc Λ w lam Om := by
  intro F E _ _ _ _ _ σ B hB nS nT JS JT hS hT ξ₀ _ hξ Λ hg hsd hc
  have hσ := LatB.sg_sg hB.cm
  obtain ⟨w, hw⟩ := LatB.exists_w hB.cm hB.unram
  obtain ⟨lam, hlam⟩ := UpperTheory.TP.W.normK F E σ B hB
  have H := isHeis_opFF hσ hS hT hξ hc hw
  have hA := LatC.lat_sd hσ hB.std hg hsd
  have hspan := GlobalTheory.T.span_heisenberg_translates_of_lattice_vacua_eq_top H _ hA (LatC.smooth_theta hg H hA)
  have hidx : ∀ p, idx (latF F E nS nT Λ) ((latF F E nS nT Λ).map (rhoFF σ JS JT p)) ≠ 0 := fun p => by
    refine LatC.idx_ne_zero hg _ (AddMonoidHom.mk' (actOF σ JS JT p.1 p.2) (GlobalTheory.FinLatF.actOF_add _ _))
      (LatC.continuous_act_right p.1 p.2) (fun l hl => actOF_mem_finSubF _ _ (lat_fin hl)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  obtain ⟨Om, h1, h2⟩ := GlobalTheory.T.exists_weil_representation_of_lattice_vacua H lam hlam _ hA hspan (rhoFF σ JS JT) (LatA.gamFF_rhoFF hS) hidx
  refine ⟨w, lam, Om, hw, hA, hspan, hidx, h1, fun p => (h2 p).1, fun p => (h2 p).2, hlam, fun x => ?_,
    LatC.near hg, LatC.near' hg, fun e he a ha => ?_⟩
  · obtain ⟨M, hM, hx⟩ := lat_den hg (x : WOF F E nS nT) x.fin
    refine ⟨2 * M, by omega, fun l hl => ?_⟩
    have h3 : gamFF σ JS JT ξ₀ B.ψ x (M • l) = 1 := by
      rw [H.nsmul_right, ← H.nsmul_left]
      exact H.iso hA hx hl
    rw [mul_smul, LatC.symplOHF_two]
    exact h3
  · obtain ⟨hf, hfc, hcc⟩ := LatB.split_parts he
    exact ⟨LatB.idem_smul_mem he.1 hf ha, LatB.idem_smul_mem hcc hfc ha⟩
end UpperTheory.TP.W
