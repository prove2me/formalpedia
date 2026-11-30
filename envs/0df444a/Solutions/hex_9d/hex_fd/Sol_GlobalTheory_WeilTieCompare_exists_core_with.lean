-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.exists_core_with
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:09.295378+00:00
-- url     : https://prove2.me/submissions/854f04ae-6202-4dfa-bf42-a97672c19f9d

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv
import Theorems.hex_0f.hex_07.Thm_GlobalTheory_WeilTieCompare_isWeil_of_tied
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
import Theorems.hex_c6.hex_e8.Thm_GlobalTheory_WeilTieCompare_isChange_kap
import Theorems.hex_3f.hex_e8.Thm_GlobalTheory_WeilTieCompare_isChange_kapT
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_WeilTieCompare_stdChar_iff
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (Wl : WeilTied D X T) (hm : ExactModulus Wl) (hc : Converges Wl)
    {P : ∀ A B : HSp D, (X.Sch A B → WA A B → ℂ) → Prop} (he : EqualRankWith T Wl.ψ P) :
    ∃ C : SplittingKernelQuotients.Core T, Match Wl C ∧
      ∀ (A B : HSp D) (hr : A.rank = B.rank), P A B fun Φ => (C.eUp A B hr.le Φ : WA A B → ℂ) := by
  have h1 : ∀ A B : HSp D, A.rank ≤ B.rank → ∃ E : X.Sch A B ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta Wl.ψ A B,
      (A.rank = B.rank → P A B fun Φ => (E Φ : WA A B → ℂ)) ∧
      (A.rank < B.rank → ∀ Φ, Wl.evS A B Φ ∘ kap A B = E Φ) ∧
      ∀ χA χB, SplittingKernelQuotients.IsSplitting A B (T.eChr χA) (T.eChr χB) → ∃ om : SplittingKernelQuotients.Rep Wl.ψ A B,
        (A.rank < B.rank → ∀ p Φ, E (Wl.om A B χA χB p Φ) = om p (E Φ)) ∧
        HeisenbergWeilMatrices.IsWeil Wl.ψ (T.eChr χA) (T.eChr χB) om ∧ (A.SigOK → ∀ (Φ : X.Sch A B) (φ : X.cusp A) (h : GA D B),
          SplittingKernelQuotients.IsQuotInt A (T.petC A) (fun g => SplittingKernelQuotients.kern om (E Φ) g h * T.ev A (φ : X.AF A) g)
            (T.ev B (X.th A B χA χB Φ φ) h)) := by
    intro A B hle
    rcases hle.eq_or_lt with hr | hr
    · obtain ⟨E, hP, hE⟩ := he A B hr
      refine ⟨E, fun _ => hP, fun h => absurd hr h.ne, fun χA χB hs => ?_⟩
      obtain ⟨om, ho⟩ := hE χA χB hs
      exact ⟨om, fun h => absurd hr h.ne, ho⟩
    · obtain ⟨E, hE⟩ := exists_equiv (isChange_kap hle) Wl.ψ_std.1.1 _ (Wl.evS_inj A B) (Wl.evS_range A B hr.ne)
      refine ⟨E, fun h => absurd h hr.ne, fun _ => hE, fun χA χB hs => ?_⟩
      obtain ⟨N, hN⟩ : ∃ N : SplittingKernelQuotients.Rep Wl.ψ A B, ∀ p Φ, E (Wl.om A B χA χB p Φ) = N p (E Φ) :=
        ⟨E.conjRingEquiv.toMonoidHom.comp (Wl.om A B χA χB), fun p Φ =>
          congrArg (fun y => E (Wl.om A B χA χB p y)) (E.symm_apply_apply Φ).symm⟩
      refine ⟨N, fun _ => hN, isWeil_of_tied Wl hm hr hs hE hN, fun hsig Φ φ h => ?_⟩
      have k : ∀ g, SplittingKernelQuotients.kern N (E Φ) g h = Wl.evS A B (Wl.om A B χA χB (g, h) Φ) 0 := fun g => by
        rw [ev_zero hE, hN]; rfl
      have c := hc A B χA χB hr.ne hs.resA hs.resB hsig
      simp only [k]
      exact ⟨c.1, fun m hv => ⟨c.2 m hv Φ φ h, Wl.th A B χA χB hr.ne hs.resA hs.resB hsig m.1 m.2 hv Φ φ h⟩⟩
  choose eUp h10 h11 om h12 h13 h14 using h1
  choose eDn h2 using fun (A B : HSp D) (hr : A.rank < B.rank) =>
    exists_equiv (isChange_kapT hr) Wl.ψ_std.1.1 _ (Wl.evS_inj B A) (Wl.evS_range B A hr.ne')
  have dn : ∀ (A B : HSp D) (hr : A.rank < B.rank) χA χB hs g h Φ,
      eDn A B hr (Wl.om B A χB χA (h, g) Φ) = om A B hr.le χA χB hs (g, h) (eDn A B hr Φ) := by
    intro A B hr χA χB hs g h Φ
    have t : ∀ Φ Φ', (∀ x : WA A B, Wl.evS B A Φ' xᵀ = Wl.evS A B Φ x) ↔ eDn A B hr Φ' = eUp A B hr.le Φ := by
      intro Φ Φ'
      rw [(kap A B).surjective.forall, Subtype.ext_iff, ← h11 A B hr.le hr, ← h2, funext_iff]
      rfl
    obtain ⟨Φ₀, h0⟩ := (eUp A B hr.le).surjective (eDn A B hr Φ)
    rw [← h0, ← h12 A B hr.le χA χB hs hr, ← t]
    exact Wl.om_swap A B χA χB hr.ne hs.resA hs.resB g h Φ₀ Φ ((t _ _).2 h0.symm)
  refine ⟨⟨Wl.ψ, (stdChar_iff _).1 Wl.ψ_std, eUp, eDn, om, h13, h14, fun A B hr χA χB hs hsig Φ G g => ?_⟩, ⟨rfl,
    fun A B hr => ⟨h11 A B hr.le hr, h2 A B hr, fun χA χB hs g h => ⟨?_, ?_⟩⟩⟩, fun A B hr => h10 A B hr.le hr⟩
  · have k : ∀ h, SplittingKernelQuotients.kern (om A B hr.le χA χB hs) (eDn A B hr Φ) g h = Wl.evS B A (Wl.om B A χB χA (h, g) Φ) 0 :=
      fun h => by rw [ev_zero (h2 A B hr), dn A B hr χA χB hs]; rfl
    have c := hc B A χB χA hr.ne' hs.resB hs.resA hsig
    simp only [k]
    exact ⟨c.1, fun m hv => ⟨c.2 m hv Φ G g, Wl.th B A χB χA hr.ne' hs.resB hs.resA hsig m.1 m.2 hv Φ G g⟩⟩
  · exact LinearMap.ext fun Φ => (LinearEquiv.eq_symm_apply _).2 (h12 A B hr.le χA χB hs hr _ Φ)
  · exact LinearMap.ext fun Φ => (LinearEquiv.eq_symm_apply _).2 (dn A B hr χA χB hs g h Φ)
end GlobalTheory.WeilTieCompare
