-- Prove2me | solution 1 for GlobalTheory.AdeleFree.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:42:11.219494+00:00
-- url     : https://prove2.me/submissions/5c006da1-0a54-480b-b049-17be818d1619

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_c6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSumIntegralBasis
import Definitions.hex_f0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordDivisible
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasis
import Theorems.hex_29.hex_8c.Thm_GlobalTheory_AdeleFree_intClosure_le
import Theorems.hex_ed.hex_96.Thm_GlobalTheory_AdeleFree_mem_ratSpan
import Theorems.hex_7e.hex_ac.Thm_GlobalTheory_AdeleFree_den_mul
import Theorems.hex_b9.hex_5b.Thm_GlobalTheory_AdeleFree_rat_mem
import Theorems.hex_de.hex_84.Thm_GlobalTheory_AdeleFree_inv_mul
import Theorems.hex_07.hex_2b.Thm_GlobalTheory_AdeleFree_cancel
import Theorems.hex_82.hex_fb.Thm_GlobalTheory_AdeleFree_mem_of_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.AdeleFree
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdeleFree
theorem _root_.solution (φ : ℚ →+* A) (O : Subring A) [IsReduced A] {β : Type} [Fintype β]
    (w : β → A) (hw : ∀ i, w i ∈ O)
    (hint : ∀ (z : ℤ) (N : ℕ), 0 < N → ∀ e ∈ O, (z : A) = N * e → (N : ℤ) ∣ z)
    (h0 : ∀ a : A, (∀ M : ℕ, 0 < M → ∃ c, c ∈ O ∧ a = (M : A) * c) → a = 0)
    (hden : ∀ a : A, ∃ M : ℕ, 0 < M ∧ (M : A) * a ∈ O)
    (hspan : ∀ a ∈ O, ∃ r : β → A, (∀ i, r i ∈ intClosure O) ∧ a = ∑ i, r i * w i)
    (hdiv : ∀ (r : β → A) (N : ℕ), 0 < N → (∀ i, r i ∈ intClosure O) →
      (∃ e, e ∈ O ∧ ∑ i, r i * w i = (N : A) * e) →
        ∀ i, ∃ s, s ∈ intClosure O ∧ r i = (N : A) * s) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (R₀ : Subring R) (_ : Algebra R A)
      (b : Module.Basis β R A), AdelicPair R R₀ ∧ IsReduced R ∧ (∀ i, b i = w i) ∧
        ∀ a : A, a ∈ O ↔ ∀ i, b.repr a i ∈ R₀ := by
  classical

  set Z := intClosure O with hZdef
  set R := ratSpan Z with hRdef
  have hZO : ∀ x ∈ Z, x ∈ O := fun x hx => intClosure_le O hx
  have hZR : ∀ x ∈ Z, x ∈ R := fun x hx => mem_ratSpan hx
  let φR : ℚ →+* R := φ.codRestrict R (rat_mem φ Z)
  let _ : Algebra ℚ R := φR.toAlgebra
  let _ : Algebra R A := (Subring.subtype R).toAlgebra
  have hsmul : ∀ (c : R) (x : A), c • x = (c : A) * x := fun _ _ => rfl
  let R₀ : Subring R := Z.comap (Subring.subtype R)
  have hmemR : ∀ c : R, ∃ M : ℕ, 0 < M ∧ (M : A) * c ∈ Z := fun c => c.2

  have hli : LinearIndependent R w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose M hM hMc using fun j => hmemR (c j)
    set K := ∏ j, M j with hKdef
    have hK : 0 < K := Finset.prod_pos fun j _ => hM j
    have hr : ∀ j, (K : A) * c j ∈ Z := by
      intro j
      have hsplit : (K : A) * c j = ((∏ k ∈ Finset.univ.erase j, M k : ℕ) : A) * ((M j : A) * c j) := by
        rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      rw [hsplit]
      exact mul_mem (natCast_mem _ _) (hMc j)
    have hc' : ∑ j, (c j : A) * w j = 0 := by simpa only [hsmul] using hc
    have hsum : ∑ j, ((K : A) * c j) * w j = 0 := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hc', mul_zero]
    have hzero : (K : A) * c i = 0 := by
      apply h0
      intro N hN
      obtain ⟨s, hs, hrs⟩ := hdiv (fun j => (K : A) * c j) N hN hr
        ⟨0, zero_mem _, by rw [hsum, mul_zero]⟩ i
      exact ⟨s, hZO s hs, hrs⟩
    exact Subtype.ext (cancel φ hK (by rw [hzero]; simp))

  have hsp : ⊤ ≤ Submodule.span R (Set.range w) := by
    rintro a -
    obtain ⟨M, hM, hMa⟩ := hden a
    obtain ⟨r, hr, hra⟩ := hspan _ hMa
    have hmem : ∀ i, φ (M : ℚ)⁻¹ * r i ∈ R := fun i =>
      ⟨M, hM, by rw [← mul_assoc, mul_comm (M : A) (φ _), inv_mul φ hM, one_mul]; exact hr i⟩
    have ha : a = ∑ i, (⟨φ (M : ℚ)⁻¹ * r i, hmem i⟩ : R) • w i := by
      simp only [hsmul]
      apply cancel φ hM
      rw [hra, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, mul_comm (M : A) (φ _), inv_mul φ hM, one_mul]
    rw [ha]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis β R A := Module.Basis.mk hli hsp
  have hb : ∀ i, b i = w i := fun i => Module.Basis.mk_apply hli hsp i
  refine ⟨R, inferInstance, inferInstance, R₀, inferInstance, b, ?_, ?_, hb, ?_⟩
  ·
    refine ⟨?_, ?_⟩
    · intro q hq
      have hq' : φ q ∈ Z := hq
      obtain ⟨z, c, hc, hzc⟩ := hq' q.den q.den_pos
      have h1 : ((q.num - q.den * z : ℤ) : A) = (q.den : A) * ((q.den : A) * c) := by
        push_cast
        rw [← den_mul φ q, hzc]
        ring
      have h2 := hint _ q.den q.den_pos _ (mul_mem (natCast_mem _ _) hc) h1
      have h3 : (q.den : ℤ) ∣ q.num := by
        have h4 := dvd_add h2 (dvd_mul_right (q.den : ℤ) z)
        simpa using h4
      have h5 : q.den = 1 :=
        Nat.eq_one_of_dvd_coprimes q.reduced.symm dvd_rfl (Int.natCast_dvd.mp h3)
      exact ⟨q.num, ((Rat.den_eq_one_iff q).mp h5).symm⟩
    · intro M hM r
      obtain ⟨K, hK, hKr⟩ := hmemR r
      obtain ⟨z, c, hc, hzc⟩ := hKr (K * M) (Nat.mul_pos hK hM)
      have hcZ : c ∈ Z := by
        apply mem_of_mul φ O hint (Nat.mul_pos hK hM) hc
        have hkm : ((K * M : ℕ) : A) * c = (K : A) * r - z := by rw [hzc]; ring
        rw [hkm]
        exact sub_mem hKr (intCast_mem _ _)
      refine ⟨(z : ℚ) / K, ⟨c, hZR c hcZ⟩, hcZ, ?_⟩
      apply Subtype.ext
      have hk : (K : A) * φ ((z : ℚ) / K) = z := by
        rw [← map_natCast φ K, ← map_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK.ne'),
          map_intCast]
      change (r : A) = φ ((z : ℚ) / K) + (M : A) * c
      apply cancel φ hK
      rw [hzc, mul_add, hk]
      push_cast
      ring
  · exact isReduced_of_injective (Subring.subtype R) Subtype.val_injective
  · intro a
    have hrep : a = ∑ i, (b.repr a i : A) * w i := by
      conv_lhs => rw [← b.sum_repr a]
      simp only [hsmul, hb]
    constructor
    · intro ha i
      obtain ⟨r, hr, hra⟩ := hspan a ha
      let c : β → R := fun j => ⟨r j, hZR _ (hr j)⟩
      have hdiff : ∑ j, (b.repr a j - c j) • b j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, b.sum_repr]
        rw [sub_eq_zero]
        simp only [hsmul, hb]
        exact hra
      have h := Fintype.linearIndependent_iff.1 b.linearIndependent _ hdiff i
      rw [sub_eq_zero.1 h]
      exact hr i
    · intro h
      rw [hrep]
      exact Subring.sum_mem _ fun i _ => mul_mem (hZO _ (h i)) (hw i)
end GlobalTheory.AdeleFree
