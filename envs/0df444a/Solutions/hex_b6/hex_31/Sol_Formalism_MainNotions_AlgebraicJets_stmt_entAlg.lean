-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.stmt_entAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:47.012747+00:00
-- url     : https://prove2.me/submissions/ed7534a0-f711-4980-b623-86efb3ff38ee

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_27.hex_af.Thm_Formalism_MainNotions_AlgebraicJets_range_embLL_subset
import Theorems.hex_d7.hex_f9.Thm_Formalism_MainNotions_AlgebraicJets_ker_alg
import Theorems.hex_ed.hex_40.Thm_Formalism_MainNotions_AlgebraicJets_evenN
import Theorems.hex_5e.hex_45.Thm_Formalism_MainNotions_AlgebraicJets_exists_map_eq
import Theorems.hex_44.hex_c5.Thm_Formalism_MainNotions_AlgebraicJets_coeff_map_mem
import Theorems.hex_6b.hex_b1.Thm_Formalism_MainNotions_AlgebraicJets_evFr_map
import Theorems.hex_d2.hex_0f.Thm_Formalism_MainNotions_AlgebraicJets_exists_jetPoly
import Theorems.hex_26.hex_9c.Thm_Formalism_MainNotions_AlgebraicJets_evF_detP
import Theorems.hex_c0.hex_15.Thm_Formalism_MainNotions_AlgebraicJets_dgen_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
    (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (O : GL3Theta.LiftObj D C)
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (i : ℕ) : StatementJetEntriesAlgebraic M O cc δ e i := by
  rintro hc h0 ha ht hi ⟨dg, hKer, hL, hρ, hS, hT, hF⟩ a
  have hΘ := ker_alg D cc δ e hc h0 ha ht O i (evenN D.R i) (evenN D.R (i + 1)) hKer
  have hmem : M.emb i ((M.lat i).b a) ∈ M.Fi i := by
    rw [← (M.emb_basis i).2]; exact Submodule.subset_span ⟨a, rfl⟩
  refine hT Qbar (range_embLL_subset D) _ (hF _ hmem) fun c' => ?_
  choose Q hQL hQH hQ using hS a
  choose Q₀ hQ₀ using fun c => exists_map_eq Qbar (Q c) (fun α => range_embLL_subset D (hQL c α))
  choose R hR using fun c => exists_jetPoly D Qbar (fun τ => ⟨O.dgen τ, dgen_alg O τ⟩) (Q₀ c) (O.Th i c c') (hΘ c c')
  refine ⟨fun τ => (C.sDiv i τ).toNat, MvPolynomial.map (algebraMap Qbar ℂ) ((∏ τ, detP D Qbar _ τ ^ (-(C.sDiv i τ)).toNat) *
    ∑ c, MvPolynomial.C ((((Nat.card (C.stab i c) : ℕ) : Qbar))⁻¹ * (⟨C.rhoDet i c, hρ.1 c⟩ * ⟨C.rhoDet' i c', hρ.2 c'⟩)) * R c),
    fun α => coeff_map_mem _ _ _, fun y' => ?_⟩
  rw [evFr_map, map_mul, map_prod, map_sum]
  have hK : C.K i (M.emb i ((M.lat i).b a)) c' y' = (∏ τ, C.de (i + 1) y' τ ^ C.sDiv i τ)⁻¹ *
      ∑ c, (((Nat.card (C.stab i c) : ℕ) : ℂ))⁻¹ * (C.rhoDet i c * C.rhoDet' i c') * evF D Qbar (O.frm (i + 1) y') (R c) := by
    simp only [ColumnChain.K, Formalism.ThetaLiftIndependence.kerOpM, ColumnChain.wt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ColumnChain.Kmap,
      LinearMap.smul_apply, LinearMap.comp_apply, ColumnChain.divDe, mulFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hQ c, hL c c' (Q c) (hQH c) y', hR c, hQ₀ c]
    ring
  rw [hK, ← mul_assoc]
  congr 1
  · rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_pow, evF_detP, ← O.frm_de (i + 1) hi y' τ]
    have hne : C.de (i + 1) y' τ ≠ 0 := C.de_ne (i + 1) y' τ
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hne]
    congr 1
    beta_reduce
    omega
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    congr 1
    simp [evF]
end Formalism.MainNotions.AlgebraicJets
