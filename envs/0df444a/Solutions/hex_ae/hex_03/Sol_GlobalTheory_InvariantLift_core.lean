-- Prove2me | solution 1 for GlobalTheory.InvariantLift.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:00.886255+00:00
-- url     : https://prove2.me/submissions/9e7de8d3-8d28-4b65-b351-46f939b2355a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_a6.hex_aa.Thm_GlobalTheory_InvariantLift_mem_range_iff
import Theorems.hex_59.hex_9d.Thm_GlobalTheory_InvariantLift_co_sum
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_InvariantLift_Phi_tmul
import Theorems.hex_9e.hex_53.Thm_GlobalTheory_InvariantLift_co_Phi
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
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]
namespace GlobalTheory.InvariantLift
theorem _root_.solution {ι : Type} [Fintype ι] (bT : Basis ι R T) (bV : Basis ι F V)
    (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) (hb : ∀ k, i (bT k) = bV k)
    (r : R) (Sa Se Sb : Submodule F B) (Ne Nb : Submodule R M) (hbe : Sb ≤ Se)
    (ha : ∀ m, β m ∈ Sa) (he : ∀ m, β m ∈ Se ↔ m ∈ Ne) (hbb : ∀ m, β m ∈ Sb ↔ m ∈ Nb)
    (hden : ∀ x ∈ Sa, ∃ (k : ℕ) (m : M), algebraMap R F r ^ k • x - β m ∈ Sb)
    {G : Type} (ρT : G → T →ₗ[R] T) (ρM : G → M →ₗ[R] M) (ρV : G → V →ₗ[F] V) (ρB : G → B →ₗ[F] B)
    (hiρ : ∀ g t, i (ρT g t) = ρV g (i t)) (hβρ : ∀ g m, β (ρM g m) = ρB g (β m))
    (hSb : ∀ g, ∀ x ∈ Sb, ρB g x ∈ Sb)
    (qe : G → (M ⧸ Ne) →ₗ[R] (M ⧸ Ne)) (hqe : ∀ g m, qe g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (qb : G → (M ⧸ Nb) →ₗ[R] (M ⧸ Nb)) (hqb : ∀ g m, qb g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (ht : ∀ y ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype),
      (∀ g, TensorProduct.map (ρV g) (ρB g) y - y ∈ LinearMap.range (LinearMap.lTensor V Se.subtype)) →
      ∃ w, (∀ g, TensorProduct.map (ρV g) (ρB g) w = w) ∧
        w ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype) ∧
        y - w ∈ LinearMap.range (LinearMap.lTensor V Se.subtype))
    (p : (M ⧸ Nb) →ₗ[R] (M ⧸ Ne)) (hp : ∀ m, p (Submodule.Quotient.mk m) = Submodule.Quotient.mk m)
    (z : T ⊗[R] (M ⧸ Ne)) (hz : ∀ g, TensorProduct.map (ρT g) (qe g) z = z) :
    ∃ (k : ℕ) (x : T ⊗[R] (M ⧸ Nb)), (∀ g, TensorProduct.map (ρT g) (qb g) x = x) ∧
      LinearMap.lTensor T p x = r ^ k • z := by
  classical
  set Φ := Phi i hi β hβ with hΦ
  have hco : ∀ x k, co bV k (Φ x) = β (co bT k x) := co_Phi bT bV i hi β hβ hb
  have hker : ∀ (S : Submodule F B) (N : Submodule R M), (∀ m, β m ∈ S ↔ m ∈ N) → ∀ x,
      Φ x ∈ LinearMap.range (LinearMap.lTensor V S.subtype) ↔ LinearMap.lTensor T N.mkQ x = 0 := by
    intro S N h x
    rw [← LinearMap.mem_ker, lTensor_mkQ, mem_range_iff bV, mem_range_iff bT]
    simp only [hco, h]
  have hequi : ∀ g x, Φ (TensorProduct.map (ρT g) (ρM g) x) = TensorProduct.map (ρV g) (ρB g) (Φ x) := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => simp only [hΦ, map_tmul, Phi_tmul, hiρ, hβρ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsm : ∀ (c : R) x, Φ (c • x) = algebraMap R F c • Φ x := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => rw [smul_tmul', hΦ, Phi_tmul, Phi_tmul, hi, smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hq : ∀ (N : Submodule R M) (q : G → (M ⧸ N) →ₗ[R] (M ⧸ N)),
      (∀ g m, q g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m)) → ∀ g x,
      TensorProduct.map (ρT g) (q g) (LinearMap.lTensor T N.mkQ x) =
        LinearMap.lTensor T N.mkQ (TensorProduct.map (ρT g) (ρM g) x) := by
    intro N q h g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t m => simp [h]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨z', rfl⟩ := LinearMap.lTensor_surjective T Ne.mkQ_surjective z
  obtain ⟨w, hwG, hwa, hwe⟩ := ht (Φ z') (by
      rw [mem_range_iff bV]; intro k; rw [hco]; exact ha _) (by
      intro g
      rw [← hequi, ← map_sub, hker Se Ne he, map_sub, ← hq Ne qe hqe, hz, sub_self])
  rw [mem_range_iff bV] at hwa
  choose n m hm using fun k => hden _ (hwa k)
  set N := ∑ k, n k with hN
  have hle : ∀ k, n k ≤ N := fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  set x' : T ⊗[R] M := ∑ k, bT k ⊗ₜ[R] (r ^ (N - n k) • m k) with hx'
  have hx : algebraMap R F r ^ N • w - Φ x' ∈ LinearMap.range (LinearMap.lTensor V Sb.subtype) := by
    rw [mem_range_iff bV]
    intro k
    rw [map_sub, map_smul, hco, hx', co_sum, hβ, map_pow]
    have := Sb.smul_mem (algebraMap R F r ^ (N - n k)) (hm k)
    rwa [smul_sub, smul_smul, ← pow_add, Nat.sub_add_cancel (hle k)] at this
  refine ⟨N, LinearMap.lTensor T Nb.mkQ x', fun g => ?_, ?_⟩
  · rw [hq Nb qb hqb, ← sub_eq_zero, ← map_sub, ← hker Sb Nb hbb, map_sub, hequi]
    have h1 : TensorProduct.map (ρV g) (ρB g) (algebraMap R F r ^ N • w - Φ x') ∈
        LinearMap.range (LinearMap.lTensor V Sb.subtype) := by
      obtain ⟨u, hu⟩ := hx
      rw [← hu]
      clear hu
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul t m => exact ⟨ρV g t ⊗ₜ[F] ⟨_, hSb g _ m.2⟩, rfl⟩
      | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    rw [map_sub, map_smul, hwG] at h1
    have := Submodule.sub_mem _ hx h1
    convert this using 1
    abel
  · have h2 : LinearMap.lTensor T p (LinearMap.lTensor T Nb.mkQ x') = LinearMap.lTensor T Ne.mkQ x' := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      congr 2
      ext m
      exact hp m
    rw [h2, ← map_smul, ← sub_eq_zero, ← map_sub, ← hker Se Ne he, map_sub, hsm, map_pow]
    have h3 : algebraMap R F r ^ N • w - Φ x' ∈ LinearMap.range (LinearMap.lTensor V Se.subtype) := by
      rw [mem_range_iff bV] at hx ⊢
      exact fun k => hbe (hx k)
    have := Submodule.neg_mem _ (Submodule.add_mem _ h3 (Submodule.smul_mem _ (algebraMap R F r ^ N) hwe))
    convert this using 1
    rw [smul_sub]
    abel
end GlobalTheory.InvariantLift
