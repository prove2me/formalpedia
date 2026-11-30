-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.unfoldAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:46:56.648375+00:00
-- url     : https://prove2.me/submissions/4bf7da43-f2fe-4b49-961d-e0dcc8c1c079

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_04.hex_0f.Thm_GlobalTheory_UnfoldingCompare_allSome_congr
import Theorems.hex_c1.hex_b8.Thm_GlobalTheory_UnfoldingCompare_isChoice_eval
import Theorems.hex_f5.hex_78.Thm_GlobalTheory_UnfoldingCompare_isChoice_allSome
import Theorems.hex_ce.hex_fd.Thm_GlobalTheory_UnfoldingCompare_IsChoice_value_iff
import Theorems.hex_1b.hex_1e.Thm_GlobalTheory_UnfoldingCompare_arch_iff
import Theorems.hex_c7.hex_37.Thm_GlobalTheory_UnfoldingCompare_norm_coords
import Theorems.hex_6b.hex_2d.Thm_GlobalTheory_UnfoldingCompare_emb_star
import Theorems.hex_d9.hex_06.Thm_GlobalTheory_UnfoldingCompare_fundamentalDomain_ne_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
namespace GlobalTheory.UnfoldingCompare
theorem _root_.solution (D : D7) : letI := D.host.cmStar
    ∀ (W W' : HSpace D.host.E) (P Q P' Q' : ℕ) (s : Bool) (x : W.V), P' + Q' + 1 = P + Q →
      W.hT x x = (if s then 1 else -1) →
      (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.UnfoldAt D W W' P Q P' Q' (if s then 1 else -1) x ↔
        IndefiniteRowSideFullHecke.LatticeTensorUnfolding.UnfoldAt D W W' P Q P' Q' s x) := by
  letI := D.host.cmStar
  intro W W' P Q P' Q' s x hc hx
  have key : ∀ (μ : Measure (HA (AF D.host.F) D.sp.cm.sig W.gram))
      (𝓕 : Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) (m : ℝ≥0∞), m ≠ 0 → m ≠ ⊤ →
      ((AllSome (fun θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) =>
        ∀ ρ, IsInfEmb (embOf D ρ) (θ ρ)) fun θ =>
      AllSome (fun A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin W.rank) ℂ =>
        ∀ ρ, (A ρ)ᴴ * Formalism.UG.Jpq P Q * A ρ = W.gram.map (embOf D ρ)) fun A =>
      AllSome (fun j : D.what₂.Tau → (UpqT P' Q' →* UpqT P Q) =>
        ∀ ρ, IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsStabEmb (A ρ *ᵥ fun i => embOf D ρ (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.coordTup W x 0 i)) (j ρ)) fun j =>
      AllSome (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsQuotientMeasure (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j) (Measure.pi fun _ => D.cd.cd P' Q')
        (Measure.pi fun _ => D.cd.cd P Q)) fun ν =>
      AllSome (fun pt : (D.what₂.Tau → UpqT P Q) →
          (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E) =>
        ∀ g ρ, IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.infCoord (θ ρ) (A ρ) (pt g) =
          UpqT.mat (g ρ)⁻¹ *ᵥ (A ρ *ᵥ fun i => embOf D ρ (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.coordTup W x 0 i))) fun pt =>
      ∀ Φi : (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E) → ℝ≥0∞, Measurable Φi →
        ∫⁻ h in 𝓕, ∑' x' : {x' : W.V // W.hT x' x' = (if s then 1 else -1)},
            IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.atInv D.sp.cm.sig W.gram (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.phiLat (L0c D W) Φi) h
              (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.coordTup W x'.1) ∂μ =
          m * ∫⁻ c, Φi (pt (Quotient.out c)) ∂ν) ↔
      ∀ Φi : (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E) → ℝ≥0∞, Measurable Φi →
        ∃ I : ℝ≥0∞, IndefiniteRowSideFullHecke.LatticeTensorUnfolding.IsInfQuotIntegral D W P Q P' Q' x Φi I ∧
          ∫⁻ h in 𝓕, ∑' x' : {x' : W.V // W.hT x' x' = (if s then 1 else -1)},
            IndefiniteRowSideFullHecke.LatticeTensorUnfolding.atInv D.sp.cm.sig W.gram (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.latTensor (L0c D W) Φi) h
              (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.coords W x'.1) ∂μ = m * I) := by
    intro μ 𝓕 m hm hm'
    refine Iff.trans (allSome_congr fun θ _ => allSome_congr fun A hA =>
      arch_iff hc (fun ρ => A ρ *ᵥ fun i => embOf D ρ (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.coordTup W x 0 i)) (fun ρ => ?_) _ _ _
        (fun j ν (pt : (D.what₂.Tau → UpqT P Q) →
          (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E)) =>
          ∀ Φi : (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E) → ℝ≥0∞, Measurable Φi →
            ∫⁻ h in 𝓕, ∑' x' : {x' : W.V // W.hT x' x' = (if s then 1 else -1)},
              IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.atInv D.sp.cm.sig W.gram (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.phiLat (L0c D W) Φi) h
                (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.coordTup W x'.1) ∂μ =
            m * ∫⁻ c, Φi (pt (Quotient.out c)) ∂ν)) ?_
    · have := norm_coords W (embOf D ρ) (emb_star D _) (A ρ) (hA ρ) x
      refine fun h0 => ?_
      have h1 := this.symm.trans h0
      rw [hx] at h1
      cases s <;> simp at h1
    · exact IsChoice.value_iff
        (isChoice_allSome _ _ fun θ => isChoice_allSome _ _ fun A => isChoice_allSome _ _ fun C =>
          isChoice_allSome _ _ fun (j : (D.what₂.Tau → UpqT P' Q') →* (D.what₂.Tau → UpqT P Q)) =>
          isChoice_allSome _ _ fun (o : (D.what₂.Tau → UpqT P Q) →
            (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E)) =>
          isChoice_allSome _ _ fun ν =>
          isChoice_eval (fun Φi : (Fin 1 → Fin W.rank → Ainf D.host.F ⊗[D.host.F] D.host.E) → ℝ≥0∞ =>
            ∫⁻ c : IndefiniteRowSideFullHecke.LatticeTensorUnfolding.RCosets j, Φi (o c.out) ∂ν))
        Measurable (fun _ => 0) measurable_const _ hm hm'
  constructor
  · intro h μ μ' hμ hμ' 𝓕 𝓕' h1 h2 h3 h4
    haveI := hμ'.1
    exact (key μ 𝓕 _ (fundamentalDomain_ne_zero _ _ μ' h2) h4.ne).1 (h μ μ' 𝓕 𝓕' hμ hμ' h1 h2 h3 h4)
  · intro h μ μ' 𝓕 𝓕' hμ hμ' h1 h2 h3 h4
    haveI := hμ'.1
    exact (key μ 𝓕 _ (fundamentalDomain_ne_zero _ _ μ' h2) h4.ne).2 (h μ μ' hμ hμ' 𝓕 𝓕' h1 h2 h3 h4)
end GlobalTheory.UnfoldingCompare
