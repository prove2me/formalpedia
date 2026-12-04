-- Prove2me | solution 1 for GlobalTheory.DecomplDense.nearPi_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:19:22.996493+00:00
-- url     : https://prove2.me/submissions/58b12786-2382-48f9-8340-2e75de2e8141

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosureStatement
import Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootsMemFrobeniusPerfectionModStatement
import Definitions.hex_ac.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfection
import Theorems.hex_13.hex_08.Thm_GlobalTheory_DecomplDense_InPerf_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
namespace GlobalTheory.DecomplDense
section Perf
variable {E R : Type} [CommRing E] [CommRing R] (ι : E →+* R) (φ : R →+* R) (p : ℕ)
variable {ι φ p}
private theorem sum_crd_lemma {Z O W : Type} [CommRing Z] [CommRing O] [Algebra Z O] [CommRing W]
    [Algebra Z W] {n : ℕ} (b : Module.Basis (Fin n) Z O) (z : O ⊗[Z] W) :
    ∑ i, b i ⊗ₜ[Z] crd b i z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul o w =>
    simp only [crd, TensorProduct.lift.tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.lsmul_apply]
    simp_rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    simpa [Module.Basis.coord_apply] using b.sum_repr o
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
private theorem eq_l_mul_lemma_2 {l : ℕ} [Fact l.Prime] (a : WittVector l (Cb l)) (ha : a.coeff 0 = 0) :
    ∃ r : WittVector l (Cb l), a = (l : WittVector l (Cb l)) * r := by
  by_cases h0 : a = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul a h0
  cases m with
  | zero => simp only [pow_zero, one_mul] at ha; exact absurd ha hb
  | succ m => exact ⟨(l : WittVector l (Cb l)) ^ m * b, by ring⟩
private theorem coeff_step_lemma_4 {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
    (LL : FinExt l) (s N k : ℕ) (y : RW LL) (i : Fin (Module.finrank ℤ_[l] ↥(OL LL))) (u v : OCb l)
    (h : algebraMap (OCb l) (Cb l) ((AI.εroot s - 1) ^ N) * (crd (basisO LL) i y).coeff 0 =
      algebraMap (OCb l) (Cb l) (u + (AI.εroot s - 1) ^ k * v)) :
    ∃ r : WittVector l (Cb l),
      inclW l (piW AI s) ^ N * crd (basisO LL) i y - inclW l (WittVector.teichmuller l u) -
        inclW l (piW AI s) ^ k * inclW l (WittVector.teichmuller l v) = (l : WittVector l (Cb l)) * r := by
  have hcc : ∀ z : Ainf l, (WittVector.constantCoeff : WittVector l (Cb l) →+* Cb l) (inclW l z) =
      algebraMap (OCb l) (Cb l) ((WittVector.constantCoeff : WittVector l (OCb l) →+* OCb l) z) := by
    intro z
    simp [inclW, WittVector.map_coeff]
  apply eq_l_mul_lemma_2
  rw [← WittVector.constantCoeff_apply]
  simp only [map_sub, map_mul, map_pow, hcc, piW, map_one, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] at h ⊢
  simp only [map_add, map_mul, map_pow, map_sub, map_one] at h
  linear_combination h
set_option maxHeartbeats 1000000 in
private theorem nearPi_sum_lemma_5 {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
    (LL : FinExt l) (s N k : ℕ) (y : RW LL) (u v : Fin (Module.finrank ℤ_[l] ↥(OL LL)) → OCb l)
    (r : Fin (Module.finrank ℤ_[l] ↥(OL LL)) → WittVector l (Cb l))
    (hr : ∀ i, inclW l (piW AI s) ^ N * crd (basisO LL) i y - inclW l (WittVector.teichmuller l (u i)) -
        inclW l (piW AI s) ^ k * inclW l (WittVector.teichmuller l (v i)) = (l : WittVector l (Cb l)) * r i) :
    NearPi AI LL s k (piR AI LL s ^ N * y -
      ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] inclW l (WittVector.teichmuller l (u i))) := by
  have hR : ∀ (o : ↥(OL LL)) (a : Ainf l), inclR LL (o ⊗ₜ[ℤ_[l]] a) = o ⊗ₜ[ℤ_[l]] inclW l a := by
    intro o a
    unfold inclR
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hl : ((l : ℕ) : RW LL) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] ((l : ℕ) : WCb l) := by
    rw [← map_natCast (Algebra.TensorProduct.includeRight (R := ℤ_[l]) (A := ↥(OL LL)) (B := WCb l)) l]
    rfl
  have hsm : ∀ (o : ↥(OL LL)) (w : WCb l),
      ((l : ℕ) : RW LL) * (o ⊗ₜ[ℤ_[l]] w) = o ⊗ₜ[ℤ_[l]] (((l : ℕ) : WCb l) * w) := by
    intro o w
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul]
  have e1 : inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s) ^ N * y =
      ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] (inclW l (piW AI s) ^ N * crd (basisO LL) i y) := by
    conv_lhs => rw [← sum_crd_lemma (basisO LL) y]
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_pow, one_mul]
  have e2 : inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s) ^ k *
      (inclR LL : RA LL →+* RW LL) (∑ i, basisO LL i ⊗ₜ[ℤ_[l]] WittVector.teichmuller l (v i)) =
      ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] (inclW l (piW AI s) ^ k * inclW l (WittVector.teichmuller l (v i))) := by
    change inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s) ^ k *
      inclR LL (∑ i, basisO LL i ⊗ₜ[ℤ_[l]] WittVector.teichmuller l (v i)) = _
    rw [map_sum]
    simp only [hR]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_pow, one_mul]
  have e3 : ((l : ℕ) : RW LL) * ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] r i =
      ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] (((l : ℕ) : WCb l) * r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hsm _ _
  unfold NearPi Near piR
  refine ⟨∑ i, basisO LL i ⊗ₜ[ℤ_[l]] WittVector.teichmuller l (v i), ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] r i, ?_⟩
  rw [e1, e2, e3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : inclW l (piW AI s) ^ N * crd (basisO LL) i y - inclW l (WittVector.teichmuller l (u i)) =
      inclW l (piW AI s) ^ k * inclW l (WittVector.teichmuller l (v i)) + (l : WittVector l (Cb l)) * r i := by
    rw [← hr i]; ring
  rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_add, key]
end Perf
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.DecomplDense
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.DecomplDense
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.DecomplDense
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (s N k : ℕ)
    (y : RW LL) (u v : Fin (Module.finrank ℤ_[l] ↥(OL LL)) → OCb l)
    (h : ∀ i, algebraMap (OCb l) (Cb l) ((AI.εroot s - 1) ^ N) * (crd (basisO LL) i y).coeff 0 =
      algebraMap (OCb l) (Cb l) (u i + (AI.εroot s - 1) ^ k * v i)) :
    NearPi AI LL s k (piR AI LL s ^ N * y -
      ∑ i, basisO LL i ⊗ₜ[ℤ_[l]] inclW l (WittVector.teichmuller l (u i))) := by
  classical
  choose r hr using fun i => coeff_step_lemma_4 AI LL s N k y i (u i) (v i) (h i)
  exact nearPi_sum_lemma_5 AI LL s N k y u v r hr
end GlobalTheory.DecomplDense
