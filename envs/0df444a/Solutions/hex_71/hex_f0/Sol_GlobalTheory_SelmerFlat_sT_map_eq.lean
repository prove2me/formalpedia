-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.sT_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:42.436161+00:00
-- url     : https://prove2.me/submissions/4be0f26a-0e02-488b-9883-82657d11ce2c

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_de.hex_d9.Thm_GlobalTheory_SelmerFlat_exists_gen_ind
import Theorems.hex_60.hex_d7.Thm_GlobalTheory_SelmerFlat_mapH_selAll
import Theorems.hex_f6.hex_eb.Thm_GlobalTheory_SelmerFlat_nlen_eq
import Theorems.hex_34.hex_30.Thm_GlobalTheory_SelmerFlat_pushKO_WKG
import Theorems.hex_92.hex_54.Thm_GlobalTheory_SelmerFlat_exists_comp_kog
import Theorems.hex_63.hex_4f.Thm_GlobalTheory_SelmerFlat_extCond_inc
import Theorems.hex_58.hex_cf.Thm_GlobalTheory_SelmerFlat_extCond_p
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
namespace GlobalTheory.SelmerFlat
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (Q : Finset (PlE D.host)) (O₁ O₂ : Type)
    [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁] [CommRing O₂] [IsDomain O₂]
    [IsDiscreteValuationRing O₂] (f : D.ntw.O0 i →+* O₁) (hf : Function.Injective f) (g : O₁ →+* O₂)
    (hg : Function.Injective g) [IsLocalHom g] (ψ : Formalism.MainNotions.N.GE D.nd →* O₁ˣ),
    sT D.loc D.ntwbr i s Q (g.comp f) (hg.comp hf) ((Units.map g.toMonoidHom).comp ψ) =
      sT D.loc D.ntwbr i s Q f hf ψ := by
  intro D i s Q O₁ O₂ _ _ _ _ _ _ f hf g hg hl ψ
  letI := g.toAlgebra
  haveI : IsLocalHom (algebraMap O₁ O₂) := hl
  haveI : FaithfulSMul O₁ O₂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  obtain ⟨ι, b, hb, hb'⟩ := exists_gen_ind O₁ O₂
  obtain ⟨S, hS⟩ := exists_comp_kog hg hb hb' D.R.r
  have hi : ∀ γ m, S.inc (WKG (latTpsi D.ntw i s f ψ) γ m) =
      WKG (latTpsi D.ntw i s (g.comp f) ((Units.map g.toMonoidHom).comp ψ)) γ (S.inc m) := by
    intro γ m
    rw [hS]
    refine pushKO_WKG g hg _ _ (fun γ => ?_) γ m
    ext j j'
    simp [latTpsi, twistM, mapM, ← map_inv]
  refine nlen_eq ((S.h1 hi).sub _ _ ?_ fun a => ?_) hb _
  · refine mapH_selAll S.inc hi _ _ _ _ _ fun v x hx => ?_
    unfold condL at hx ⊢
    split_ifs at hx ⊢
    · exact extCond_inc f hf hg S hS _ _ _ x hx
    · trivial
  · refine mapH_selAll (S.p a) (S.p_rep hi a) _ _ _ _ _ fun v x hx => ?_
    haveI : CompactSpace (Dec (F := D.host.E) (D.nd.plOm.1 v)) :=
      isCompact_iff_compactSpace.1 (isClosed_Dec _).isCompact
    unfold condL at hx ⊢
    split_ifs at hx ⊢
    · exact extCond_p f hf hg S hS _ _ hb a _ x hx
    · trivial
end GlobalTheory.SelmerFlat
