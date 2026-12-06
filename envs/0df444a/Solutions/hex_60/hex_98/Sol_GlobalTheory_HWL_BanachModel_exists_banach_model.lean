-- Prove2me | solution 1 for GlobalTheory.HWL.BanachModel.exists_banach_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:48.983478+00:00
-- url     : https://prove2.me/submissions/7ffa5370-7cbf-42f6-924a-a193d1ff7862

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
import Theorems.hex_ef.hex_ba.Thm_GlobalTheory_HWL_BanachModel_bounded
import Theorems.hex_dc.hex_82.Thm_GlobalTheory_HWL_BanachModel_continuous_of_alg
import Theorems.hex_c6.hex_c5.Thm_GlobalTheory_HWL_BanachModel_pow_decay
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_HWL_BanachModel_log_tendsto
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_HWL_BanachModel_closed_of_lat
import Theorems.hex_d2.hex_4c.Thm_GlobalTheory_HWL_BanachModel_norm_l
import Theorems.hex_7d.hex_90.Thm_GlobalTheory_HWL_BanachModel_away_OL
import Theorems.hex_e1.hex_4e.Thm_GlobalTheory_HWL_BanachModel_exists_ext
import Theorems.hex_d4.hex_4c.Thm_GlobalTheory_HWL_BanachModel_ext_away
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_AwayNorm_exists_normed_away
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_15.hex_a0.Thm_GlobalTheory_ExpImage_FilB_le_Lat
import Theorems.hex_18.hex_9f.Thm_GlobalTheory_ExpImage_mem_FilB_of_forall_Lat
import Theorems.hex_26.hex_cb.Thm_GlobalTheory_ExpImage_pow_mul_mem_Lat_iff
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff
import Theorems.hex_14.hex_71.Thm_GlobalTheory_T_exists_coeffTensorAcris_with_frobenius_galois
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
set_option maxHeartbeats 2000000
namespace GlobalTheory.HWL.BanachModel
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (LL : FinExt l) (β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B), IsBeta AI β → ∃ (N : Type) (_ : NormedCommRing N) (_ : CompleteSpace N) (c : ↥LL.1 →+* N) (b : RA LL →+* N) (κ : N →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (φ : N →+* N) (γ : GQ l → (N →+* N)) (t : N), ((∀ y, κ (b y) = β y) ∧ (∀ o w, φ (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] WittVector.frobenius w)) ∧ (∀ x, κ (φ x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) P.φB (κ x)) ∧ (∀ g o w, γ g (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] AI.actW g w)) ∧ (∀ g x, κ (γ g x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.actQ g).toAlgHom (κ x)) ∧ κ t = (1 : ↥LL.1) ⊗ₜ[ℚ_[l]] P.tB) ∧ (∃ C : ℝ, ∀ x : ↥LL.1, ‖c x‖ ≤ C * ‖x‖) ∧ (∀ y, ‖b y‖ ≤ 1) ∧ (∀ o : ↥(OL LL), b (o ⊗ₜ[ℤ_[l]] (1 : Ainf l)) = c (o : ↥LL.1)) ∧ (∀ x, κ (c x) = x ⊗ₜ[ℚ_[l]] (1 : P.R.B)) ∧ (Continuous φ ∧ ∀ x, φ (c x) = c x) ∧ (∀ g, Continuous (γ g) ∧ ∀ x, γ g (c x) = c x) ∧ (∀ s : ℕ, ∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)) ^ k‖ ≤ C * r ^ k) ∧ Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c (PowerSeries.coeff k (logS LL)) * b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] AI.μ) ^ k) Filter.atTop (nhds t) ∧ ∀ (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (m : ℕ), IsClosed {x : N | Algebra.TensorProduct.productMap ι P.ιB (κ x) ∈ GlobalTheory.ExpImage.FilB P (m : ℤ)} := by
  intro l _ P AI T LL β hβ
  have hp : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨A, iA, b, κ, φ, γ, t, hG, ⟨h1, h2, h3, h4, h5, h6⟩, hnil, hlog, hbd⟩ :=
    GlobalTheory.T.exists_coeffTensorAcris_with_frobenius_galois l P AI T LL β hβ
  obtain ⟨N, iN, cN, aN, hloc, hn, hm⟩ := GlobalTheory.AwayNorm.exists_normed_away l A hp hG
  haveI := away_OL LL
  have uN : IsUnit (l : N) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := N) (l : A)
    rwa [map_natCast] at this
  have uB : IsUnit (l : ↥LL.1 ⊗[ℚ_[l]] P.R.B) := by
    have : IsUnit (l : ℚ_[l]) := (Nat.cast_ne_zero.mpr (by omega)).isUnit
    have := this.map (algebraMap ℚ_[l] (↥LL.1 ⊗[ℚ_[l]] P.R.B))
    rwa [map_natCast] at this
  obtain ⟨κ', hκ⟩ := exists_ext (p := l) (N := N) κ uB
  obtain ⟨φ', hφ⟩ := exists_ext (p := l) (N := N) ((algebraMap A N).comp φ) uN
  choose γ' hγ using fun g => exists_ext (p := l) (N := N) ((algebraMap A N).comp (γ g)) uN
  obtain ⟨c, hc⟩ := exists_ext (p := l) (N := ↥LL.1) ((algebraMap A N).comp (b.comp
    (Algebra.TensorProduct.includeLeftRingHom : ↥(OL LL) →+* ↥(OL LL) ⊗[ℤ_[l]] Ainf l))) uN
  have hc' : ∀ o : ↥(OL LL), c (algebraMap ↥(OL LL) ↥LL.1 o) =
      algebraMap A N (b (o ⊗ₜ[ℤ_[l]] (1 : Ainf l))) := hc
  have hφ' : ∀ y, φ' (algebraMap A N y) = algebraMap A N (φ y) := hφ
  have hγ' : ∀ g y, γ' g (algebraMap A N y) = algebraMap A N (γ g y) := hγ
  have hone : ∀ y : A, ‖algebraMap A N y‖ ≤ 1 := fun y => by
    simpa using (hn (algebraMap A N y) 0).mpr ⟨y, by simp⟩
  refine ⟨N, iN, cN, c, (algebraMap A N).comp b, κ', φ', γ', algebraMap A N t,
    ⟨fun y => ?_, fun o w => ?_, fun x => ?_, fun g o w => ?_, fun g x => ?_, ?_⟩,
    ⟨l, bounded hp (norm_l LL) hm c fun x hx => ?_⟩, fun y => hone _, fun o => (hc' o).symm, fun x => ?_,
    ⟨continuous_of_alg hp hn φ' φ hφ', fun x => ?_⟩,
    fun g => ⟨continuous_of_alg hp hn (γ' g) (γ g) (hγ' g), fun x => ?_⟩, fun s => ?_, ?_, fun ι m => ?_⟩
  · rw [RingHom.comp_apply, hκ, h1]
  · rw [RingHom.comp_apply, RingHom.comp_apply, hφ', h2]
  · refine ext_away (p := l) (A := A) (κ'.comp φ')
      ((Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) P.φB).toRingHom.comp κ') (fun y => ?_) x
    rw [RingHom.comp_apply, RingHom.comp_apply, hφ', hκ, hκ, h3]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, hγ', h4]
  · refine ext_away (p := l) (A := A) (κ'.comp (γ' g))
      ((Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.actQ g).toAlgHom).toRingHom.comp κ')
      (fun y => ?_) x
    rw [RingHom.comp_apply, RingHom.comp_apply, hγ', hκ, hκ, h5]
    rfl
  · rw [hκ, h6]
  · have := hc' ⟨x, (GlobalTheory.Per.Val.mem_OL_iff LL x).mpr hx⟩
    exact (congrArg norm this).trans_le (hone _)
  · refine ext_away (p := l) (A := ↥(OL LL)) (κ'.comp c)
      (Algebra.TensorProduct.includeLeftRingHom : ↥LL.1 →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hκ, h1, hβ, map_one]
    rfl
  · refine ext_away (p := l) (A := ↥(OL LL)) (φ'.comp c) c (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hφ', h2, map_one]
  · refine ext_away (p := l) (A := ↥(OL LL)) ((γ' g).comp c) c (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hγ', h4, map_one]
  · obtain ⟨d, hd, hdv⟩ := hnil s
    exact pow_decay hp hn _ d hd hdv
  · simp only [logS, PowerSeries.coeff_mk]
    exact log_tendsto hp hn c _ t hlog
  · obtain ⟨C, hC⟩ := hbd ι m
    refine closed_of_lat hp hn ((Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp κ')
      (GlobalTheory.ExpImage.FilB P (m : ℤ)) (fun n => GlobalTheory.ExpImage.Lat AI m n)
      (fun n b hb => GlobalTheory.ExpImage.FilB_le_Lat AI hb)
      (fun b hb => GlobalTheory.ExpImage.mem_FilB_of_forall_Lat l P AI T m b hb)
      (fun n b hb => (GlobalTheory.ExpImage.pow_mul_mem_Lat_iff AI (n := 0)).mpr hb) C fun y => ?_
    rw [RingHom.comp_apply, hκ]
    exact hC y
end GlobalTheory.HWL.BanachModel
