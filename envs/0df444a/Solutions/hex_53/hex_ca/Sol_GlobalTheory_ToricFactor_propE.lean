-- Prove2me | solution 1 for GlobalTheory.ToricFactor.propE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:01:00.771046+00:00
-- url     : https://prove2.me/submissions/7c62f33a-6147-446f-941a-37023fe52b12

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_35.hex_68.Thm_GlobalTheory_ToricFactor_mem_span_of_vanish_roots
import Theorems.hex_07.hex_66.Thm_GlobalTheory_ToricFactor_map_eR
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_ToricFactor_eR_res
import Theorems.hex_eb.hex_ee.Thm_GlobalTheory_ToricFactor_qOk_of_auxiliary_set
import Theorems.hex_60.hex_8d.Thm_GlobalTheory_ToricFactor_thEval_remove
import Theorems.hex_75.hex_75.Thm_GlobalTheory_ToricFactor_exists_char
import Theorems.hex_bf.hex_4a.Thm_GlobalTheory_ToricFactor_kMap_algebraMap
import Theorems.hex_f2.hex_e7.Thm_GlobalTheory_ToricFactor_exists_lift
import Theorems.hex_47.hex_69.Thm_P2M_GlobalTheory_ToricFactor_eq__eq_8d6f15173b56
import Theorems.hex_6f.hex_39.Thm_GlobalTheory_ToricFactor_isOpen_ker_resChar
import Theorems.hex_1b.hex_c3.Thm_GlobalTheory_ToricFactor_resChar_ne_one
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_ToricFactor_l_ne_zero
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_ToricFactor_residue_pow_l
import Theorems.hex_e5.hex_a5.Thm_GlobalTheory_ToricFactor_residue_norm
import Theorems.hex_00.hex_4f.Thm_GlobalTheory_ToricFactor_exists_w
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_3b.Thm_GlobalTheory_NormValExt_vK_eq
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}
open MvPolynomial
namespace GlobalTheory.ToricFactor
theorem _root_.solution (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (N0 : X.Tw → ℕ)
    (h9 : adm9 X N0) (h10 : adm10 X) : PropE X N0 := by
  classical
  rintro i lam z hi ⟨s, hs⟩ hth hz
  have hs0 : 0 ≤ s := by have := hs.2.1; omega
  have hl := l_ne_zero (X := X) i
  have hQe : QOk X i ∅ := ⟨by simp, by simp, by simp⟩
  choose y hy using h9 i hi ∅ hQe lam s hs
  have hY : algebraMap (X.O i) (FractionRing (X.O i)) (∑ δ, y δ) =
      ((X.l i : ℕ) : FractionRing (X.O i)) ^ N0 i * ∑ δ, X.th i ∅ lam δ := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => hy δ
  have hY0 : (∑ δ, y δ) ≠ 0 := by
    intro h
    rw [h, map_zero] at hY
    refine mul_ne_zero (pow_ne_zero _ ?_) hth hY.symm
    rw [← map_natCast (algebraMap (X.O i) (FractionRing (X.O i)))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hl
  refine ⟨(resChar i lam).ker, (IsDiscreteValuationRing.addVal (X.O i) (∑ δ, y δ)).toNat,
    isOpen_ker_resChar i lam, inferInstance, ?_, ?_⟩
  · have e := GlobalTheory.NormValExt.vK_eq (X.l i) hth (a := ∑ δ, y δ) (pow_ne_zero (N0 i) hl)
      (by rw [hY, map_pow, map_natCast, mul_comm])
    have hT : IsDiscreteValuationRing.addVal (X.O i) (X.l i : X.O i) ≠ ⊤ := by
      simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hl
    have he : ((IsDiscreteValuationRing.addVal (X.O i) (X.l i : X.O i)).toNat : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, ENat.toNat_eq_zero]
      rintro (h | h)
      · exact (X.O_l i) (IsDiscreteValuationRing.addVal_eq_zero_iff.1 h)
      · exact hT h
    have e2 : nval (X.O i) (X.l i) ((X.l i : X.O i) ^ N0 i) = N0 i := by
      unfold nval
      rw [IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_coe]
      push_cast
      field_simp
    rw [c0, e, e2, sub_add_cancel]
    rfl
  intro M R P d Q hM hA hSt hQ
  have hn1 : 1 < X.l i ^ M := Nat.one_lt_pow (by omega) (X.lPrime i).out.one_lt
  haveI : Fact (1 < X.l i ^ M) := ⟨hn1⟩
  choose σ hσ using fun q => exists_isFrob (N.plOm.2 (P q))
  have hx : ∀ q, X.Xv i lam (P q) = (X.lamG i lam (σ q) : (X.O i)ˣ) := fun q =>
    X.Xv_def i lam (P q) (hA.1 q _ (Or.inl rfl)).2.2.2.1 (σ q) (hσ q)
  have hnm : ∀ q, normV (P q) % (2 * X.l i ^ M) = 1 := fun q => (hA.1 q _ (Or.inl rfl)).2.2.2.2.2
  choose w hw hw1 using fun q => exists_w (X := X) i hM (hnm q) s.toNat
  let T : Fin R ⊕ Fin R → Prop := fun q => ∃ a, q = .inl a
  let Q₁ : Finset (PlE D.host) := Q.filter fun v => ∃ q, T q ∧ Over (P q) v
  have hQ₁ : ∀ v, v ∈ Q₁ ↔ ∃ q, T q ∧ Over (P q) v := fun v => by
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun ⟨q, a, b⟩ => ⟨(hQ v).2 ⟨q, b⟩, q, a, b⟩⟩
  have hQ' : ∀ v, v ∈ Q ↔ ∃ q, True ∧ Over (P q) v := fun v => by simpa using hQ v
  obtain ⟨f, hf⟩ := exists_lift h9 hi lam hs (qOk_of_auxiliary_set hA hQ') d
  obtain ⟨g, hg⟩ := exists_lift h9 hi lam hs (qOk_of_auxiliary_set hA hQ₁) d
  refine ⟨f, ⟨∏ a : Fin R, eR (C (X.lamG i lam (σ (.inr a)) : X.O i) * (1 + MvPolynomial.X (.inl a)))
      (C (((X.lamG i lam (σ (.inr a)))⁻¹ : (X.O i)ˣ) : X.O i) * (1 + MvPolynomial.X (.inl a)) ^ (X.l i ^ M - 1))
      (C (w (.inr a))) (normV (P (.inr a))), g, ?_, ?_, ?_⟩, fun k u ψ' _ h => hf k u ψ' h⟩
  · refine mem_span_of_vanish_roots (X.Ok_inj i M) (by omega) (X.zk_prim i M) _ fun u hu hu1 => ?_
    obtain ⟨ψ, hψ⟩ := exists_char hA hQ' u hu (fun q h => absurd trivial h)
    obtain ⟨ψ₁, hψ₁⟩ := exists_char hA hQ₁ u hu (by
      rintro (a | a) h
      · exact absurd ⟨a, rfl⟩ h
      · exact hu1 a)
    have e := thEval_remove h10 hi hA lam hs σ hσ M T Q₁ hQ₁ ψ₁ (Finset.univ.map Function.Embedding.inr)
      (by simp [T]) Q (fun v => by
        rw [hQ v]
        refine exists_congr fun q => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rcases q with a | a
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (by simp)) ψ (fun g => by rw [hψ, hψ₁])
    have hv : ∀ a, ψ₁ (X.art i Q₁ (σ (.inr a))) = u (.inl a) := by
      intro a
      rw [hψ₁, Fintype.prod_sum_type]
      simp only [hu1, one_pow, Finset.prod_const_one, mul_one, hSt.2 a _ _ (hσ _), toAdd_ofAdd]
      rw [Finset.prod_eq_single a]
      · simp [ZMod.val_one]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    apply IsFractionRing.injective (X.Ok i M) (FractionRing (X.Ok i M))
    rw [map_sub, map_mul, map_sub, map_mul, hf M u ψ hψ, hg M u ψ₁ hψ₁, e, map_zero, Finset.prod_map, map_prod,
      map_prod, sub_eq_zero, mul_left_comm]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Function.Embedding.inr_apply]
    rw [hx, hv, eq'_eq i M _ _ _ _ hs0 (hw _), map_eR (aeval (R := X.O i) fun q => ((u q : (X.Ok i M)ˣ) : X.Ok i M) - 1)]
    have hinv : ((u (.inl a))⁻¹ : (X.Ok i M)ˣ) = u (.inl a) ^ (X.l i ^ M - 1) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hu]
    rw [hinv]
    simp
  · have e := thEval_remove h10 hi hA lam hs σ hσ 0 (fun _ => False) ∅ (by simp) 1
      (Finset.univ.map Function.Embedding.inl) (by simp) Q₁ (fun v => by
        rw [hQ₁ v]
        simp [T, eq_comm]) 1 (fun g => rfl)
    have e1 := hg 0 1 1 (by simp)
    have e2 : thEval X i ∅ lam 0 1 = kMap X i 0 (∑ δ, X.th i ∅ lam δ) := by simp [thEval]
    have e3 := congrArg (kMap X i 0) hY
    rw [kMap_algebraMap, map_mul, map_pow, map_natCast] at e3
    have e4 : g.coeff 0 = (∏ a : Fin R, eR (X.lamG i lam (σ (.inl a)) : X.O i)
        (((X.lamG i lam (σ (.inl a)))⁻¹ : (X.O i)ˣ) : X.O i) (w (.inl a)) (normV (P (.inl a)))) * ∑ δ, y δ := by
      apply X.Ok_inj i 0
      apply IsFractionRing.injective (X.Ok i 0) (FractionRing (X.Ok i 0))
      rw [e, e2, mul_left_comm, ← e3, Finset.prod_map] at e1
      simp only [Pi.one_apply, Units.val_one, sub_self, aeval_zero'] at e1
      rw [map_mul, map_mul, map_prod, map_prod]
      refine e1.trans ?_
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Function.Embedding.inl_apply]
      rw [hx, eq'_eq i 0 _ _ _ _ hs0 (hw _), map_eR (algebraMap (X.O i) (X.Ok i 0))]
      simp
    have hu : IsUnit (∏ a : Fin R, eR (X.lamG i lam (σ (.inl a)) : X.O i)
        (((X.lamG i lam (σ (.inl a)))⁻¹ : (X.O i)ˣ) : X.O i) (w (.inl a)) (normV (P (.inl a)))) := by
      refine IsUnit.prod_univ_iff.2 fun a => ?_
      obtain ⟨c, hc⟩ := hSt.1 a _ (hσ _)
      have h1 : resChar i lam (σ (.inl a)) ≠ 1 := by
        intro h
        rw [MonoidHom.mem_ker] at hc
        apply resChar_ne_one lam hz
        simpa [h] using hc
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_eR, hw1, eR, residue_norm i hM (hnm _)]
      simp only [mul_one, sub_self, zero_mul, add_zero]
      refine mul_ne_zero (fun h => h1 (Units.ext (sub_eq_zero.1 h).symm)) (fun h => h1 ?_)
      rw [← inv_eq_one, ← map_inv]
      apply Units.ext
      rw [← map_inv] at h
      exact (sub_eq_zero.1 h).symm
    rw [e4, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.2 hu, zero_add,
      ENat.coe_toNat]
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hY0
  · choose u e hu he hue using fun a : Fin R => eR_res (Sum.inl a : Fin R ⊕ Fin R) (resChar i lam (σ (.inr a)))
      (n := X.l i ^ M) (by omega) (residue_pow_l i hM)
    refine ⟨∏ a, u a, e, ?_, he, ?_⟩
    · rw [← constantCoeff_eq, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun a _ => hu a
    · convert Ideal.zero_mem _
      rw [sub_eq_zero, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hq : ((normV (P (.inr a)) : ℕ) : MvPolynomial (Fin R ⊕ Fin R) (IsLocalRing.ResidueField (X.O i))) = 1 := by
        rw [← map_natCast C, residue_norm i hM (hnm _), map_one]
      rw [← hue, map_eR, eR, hq]
      simp [hw1, resChar]
end GlobalTheory.ToricFactor
