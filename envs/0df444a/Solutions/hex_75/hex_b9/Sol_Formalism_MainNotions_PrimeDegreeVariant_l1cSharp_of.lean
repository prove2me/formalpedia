-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.l1cSharp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:21:55.21427+00:00
-- url     : https://prove2.me/submissions/37f0ee5a-c4f3-4209-beaf-c3bf36e68ac4

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_de.hex_e9.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_level0
import Theorems.hex_d2.hex_b2.Thm_Formalism_MainNotions_PrimeDegreeVariant_adm1_alt_levelS
import Theorems.hex_dc.hex_90.Thm_Formalism_MainNotions_PrimeDegreeVariant_inj_of_normSq
import Theorems.hex_2d.hex_4f.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_of
import Theorems.hex_ef.hex_bd.Thm_Formalism_MainNotions_PrimeDegreeVariant_iotaQ_adj
import Theorems.hex_39.hex_cc.Thm_Formalism_MainNotions_PrimeDegreeVariant_iotaQ_inj
import Theorems.hex_92.hex_e3.Thm_Formalism_MainNotions_PrimeDegreeVariant_eig_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (hc : IdempotentCentral D) (h1 : Conclusion1 Y) (he : ExponentBlockSplitting Y) (hT : adm1_alt Y) (kap : ℝ)
    (hL : X.L1c0 kap) : SharpLatticeBound D kap := by
  have hV0 : ThetaUpInV0Side X.s := thetaUpInV0_of Y _ _ _ hc h1 he hT.level0
  have hVs : ThetaUpInV0Side (RowSide.sharp D) := thetaUpInV0_of Y _ _ _ hc h1 he hT.levelS
  obtain ⟨aE0, aA0, aEs, aAs, ⟨hn0, -, hi0, ht0, -, -⟩, ⟨hns, -, his, hts, -, -⟩, hty⟩ := hT
  obtain ⟨hbij, hk, ρ, hρ0, hρ, hρu, h0⟩ := hL
  have hgi := h1.2.2.2.2.1
  have hgt := h1.2.2.2.2.2.1
  have hinjs := inj_of_normSq Y.Ps.H aEs hns
  set c : D.what₂.Tup → D.what₂.FT → ℂ :=
    fun μ π => ((kap * ρ μ * ∏ j ∈ Finset.Icc 1 D.R.m, D.what₂.lamP μ j π : ℝ) : ℂ) with hcdef
  have e0 : ∀ μ σ0, X.s.iota μ (X.s.thetaUp μ (D.what₂.onb0 σ0)) = c μ (D.what₂.ft0 σ0) • D.what₂.onb0 σ0 := by
    intro μ σ0
    rw [← iotaQ_adj X.s hV0]
    exact h0 μ σ0
  have eK : ∀ μ g σ0, Y.sK.iota μ (Y.sK.thetaUp μ (Y.actEE g (aE0 (D.what₂.onb0 σ0)))) =
      c μ (D.what₂.ft0 σ0) • Y.actEE g (aE0 (D.what₂.onb0 σ0)) := by
    intro μ g σ0
    rw [hgt, hgi, ← ht0, ← hi0, e0, map_smul, map_smul]
  have eS : ∀ μ σ, Y.sK.iota μ (Y.sK.thetaUp μ (aEs (D.what₂.onb σ))) =
      c μ (D.what₂.ft σ) • aEs (D.what₂.onb σ) := by
    intro μ σ
    refine Submodule.span_induction
      (p := fun z _ => Y.sK.iota μ (Y.sK.thetaUp μ z) = c μ (D.what₂.ft σ) • z) ?_ ?_ ?_ ?_ (hty σ)
    · rintro z ⟨g, σ0, hσ, rfl⟩
      rw [← hσ]
      exact eK μ g σ0
    · simp
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb, smul_add]
    · intro t a _ ha
      rw [map_smul, map_smul, ha, smul_comm]
  have es : ∀ μ σ, (RowSide.sharp D).iota μ ((RowSide.sharp D).thetaUp μ (D.what₂.onb σ)) =
      c μ (D.what₂.ft σ) • D.what₂.onb σ := by
    intro μ σ
    apply hinjs
    rw [his, hts, eS, map_smul]
  have hne : ∀ μ σ, c μ (D.what₂.ft σ) ≠ 0 := by
    intro μ σ
    have hex : ∃ σ0, D.what₂.ft0 σ0 = D.what₂.ft σ := by
      by_contra hno
      have hempty : {z | ∃ (g : G0g D.nd) (σ0 : Fin D.what₂.D0), D.what₂.ft0 σ0 = D.what₂.ft σ ∧
          z = Y.actEE g (aE0 (D.what₂.onb0 σ0))} = ∅ := by
        ext z
        refine ⟨?_, fun h => h.elim⟩
        rintro ⟨g, σ0, hσ, -⟩
        exact hno ⟨σ0, hσ⟩
      have hz := hty σ
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hz
      have h2 : D.what₂.onb σ = 0 := hinjs (by rw [hz, map_zero])
      exact (D.what₂.onb.orthonormal.ne_zero σ) h2
    obtain ⟨σ0, hσ⟩ := hex
    rw [← hσ]
    exact eig_ne_zero X.s μ (hbij μ).2 _ (D.what₂.onb0.orthonormal.ne_zero σ0) _ (e0 μ σ0)
  refine ⟨fun μ => ⟨iotaQ_inj _ μ, ?_⟩, hk, ρ, hρ0, hρ, hρu, fun μ σ => ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← D.what₂.onb.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    refine ⟨(c μ (D.what₂.ft σ))⁻¹ • LinearMap.adjoint ((RowSide.sharp D).iotaQ μ) (D.what₂.onb σ), ?_⟩
    rw [map_smul, iotaQ_adj _ hVs, es, smul_smul, inv_mul_cancel₀ (hne μ σ), one_smul,
      OrthonormalBasis.coe_toBasis]
  · show (RowSide.sharp D).iotaQ μ (LinearMap.adjoint ((RowSide.sharp D).iotaQ μ) (D.what₂.onb σ)) = _
    rw [iotaQ_adj _ hVs]
    exact es μ σ
end Formalism.MainNotions.PrimeDegreeVariant
