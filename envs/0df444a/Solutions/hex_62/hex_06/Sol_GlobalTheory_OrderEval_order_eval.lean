-- Prove2me | solution 1 for GlobalTheory.OrderEval.order_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:18.23148+00:00
-- url     : https://prove2.me/submissions/e7e92fc3-2ea5-42de-9963-fc8b609a77fa

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSubDvdChoosePrimePowOfLtStatement
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffAevalOneAddXPowSubOneNeZeroStatement
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotDvdCoeffAevalOneAddXPowSubOneStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOneStatement
import Definitions.hex_94.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLowCoeffNotDvdOfCongrMulStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExponentStrictlyLeastWeightStatement
import Definitions.hex_f3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitFamilyOfFiniteCoefficientsStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDetermina
import Theorems.hex_94.hex_ee.Thm_GlobalTheory_OrderEval_addVal_le_iff_not_dvd
import Theorems.hex_30.hex_79.Thm_GlobalTheory_OrderEval_aeval_subst
import Theorems.hex_cc.hex_87.Thm_GlobalTheory_OrderEval_le_totient_pow
import Theorems.hex_4a.hex_0f.Thm_GlobalTheory_OrderEval_exists_low_coeff_of_limit
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_OrderEval_exists_low_coeff_of_factor
import Theorems.hex_58.hex_00.Thm_GlobalTheory_OrderEval_exists_levels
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
open scoped BigOperators
open GlobalTheory GlobalTheory.OrderEval
namespace GlobalTheory.OrderEval
theorem _root_.solution : ∀ (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Finite (IsLocalRing.ResidueField O₀)] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)], Function.Injective (algebraMap O₀ O) → ∀ (l : ℕ), l.Prime → (l : O₀) ≠ 0 → ¬ IsUnit (l : O₀) → ∀ (R D nmax M₀ : ℕ) (I J : Type) [Finite I] [Finite J] (μ : I → ℕ) (v : J → ℕ) (F : ℕ → I → MvPolynomial (Fin R ⊕ Fin R) O₀) (f Dd g : ℕ → J → MvPolynomial (Fin R ⊕ Fin R) O), (∀ M, M₀ ≤ M → ∀ x, ∃ m : Fin R ⊕ Fin R →₀ ℕ, m.degree ≤ D ∧ IsDiscreteValuationRing.addVal O₀ ((F M x).coeff m) ≤ μ x) → (∀ M, M₀ ≤ M → ∀ y, f M y - Dd M y * g M y ∈ Ideal.span (Set.range (fun i : Fin R => (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin R ⊕ Fin R) O)) ∪ Set.range (fun i : Fin R => (1 + MvPolynomial.X (Sum.inl i)) ^ (l ^ M) - 1)) ∧ IsDiscreteValuationRing.addVal O ((g M y).coeff 0) ≤ v y ∧ ∃ (u : MvPolynomial (Fin R ⊕ Fin R) (IsLocalRing.ResidueField O)) (n : Fin R → ℕ), u.coeff 0 ≠ 0 ∧ (∀ i, n i ≤ nmax) ∧ (Dd M y).map (IsLocalRing.residue O) - u * ∏ i, MvPolynomial.X (Sum.inl i) ^ n i ∈ Ideal.span (Set.range fun q => (MvPolynomial.X q : MvPolynomial (Fin R ⊕ Fin R) (IsLocalRing.ResidueField O)) ^ (l ^ M))) → ∀ ε : ℝ, 0 < ε → ∃ (M k : ℕ) (e : Fin R ⊕ Fin R → ℕ), M₀ ≤ M ∧ 1 ≤ k ∧ k ≤ M ∧ (∀ q, e q < k ∧ (l : ℝ) ^ e q / (Nat.totient (l ^ k) : ℝ) ≤ ε) ∧ ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')], Function.Injective (algebraMap O O') → ∀ ζ : O', IsPrimitiveRoot ζ (l ^ k) → (∀ x, MvPolynomial.aeval (fun q => ζ ^ (l ^ e q) - 1) ((F M x).map (algebraMap O₀ O)) ≠ 0 ∧ Formalism.MainNotions.BlochKatoReduction.Gen.nval O' l (MvPolynomial.aeval (fun q => ζ ^ (l ^ e q) - 1) ((F M x).map (algebraMap O₀ O))) ≤ (μ x : ℝ) / ((IsDiscreteValuationRing.addVal O₀ (l : O₀)).toNat : ℝ) + ε) ∧ (∀ y, MvPolynomial.aeval (fun q => ζ ^ (l ^ e q) - 1) (f M y) ≠ 0 ∧ Formalism.MainNotions.BlochKatoReduction.Gen.nval O' l (MvPolynomial.aeval (fun q => ζ ^ (l ^ e q) - 1) (f M y)) ≤ (v y : ℝ) / ((IsDiscreteValuationRing.addVal O (l : O)).toNat : ℝ) + ε) := by
  intro O₀ _ _ _ _ O _ _ _ _ _ hinj₀ l hl hl0 hlu R D nmax M₀ I J _ _ μ v F f Dd g hF hf ε hε
  classical
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible O₀
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hl0' : (l : O) ≠ 0 := by
    rw [← map_natCast (algebraMap O₀ O)]
    exact fun h => hl0 (hinj₀ (by rw [h, map_zero]))
  have hlu' : ¬ IsUnit (l : O) := by
    rw [← map_natCast (algebraMap O₀ O)]
    exact fun h => hlu (IsLocalHom.map_nonunit _ h)
  have hdv : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (π : A),
      Irreducible π → ¬ IsUnit (l : A) → π ∣ (l : A) := by
    intro A _ _ _ π hπ h
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
    exact h
  obtain ⟨a, ha⟩ := exists_low_coeff_of_limit O₀ ϖ₀ hϖ₀ l hl (hdv _ _ hϖ₀ hlu) (Fin R ⊕ Fin R)
    (R + R) finSumFinEquiv.symm D M₀ I μ F (fun M hM x => by
      obtain ⟨m, h1, h2⟩ := hF M hM x
      exact ⟨m, h1, (addVal_le_iff_not_dvd hϖ₀ _ _).1 h2⟩)
  obtain ⟨V, hV⟩ := (Set.finite_range v).bddAbove
  obtain ⟨E, W₂, hE⟩ := exists_low_coeff_of_factor O ϖ hϖ l hl (hdv _ _ hϖ hlu') R nmax V (a * R)
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : Fin R ⊕ Fin R → ℕ,
      (∀ i' i : Fin (R + R), i' < i →
        e (finSumFinEquiv.symm i') + a ≤ e (finSumFinEquiv.symm i)) ∧
      (∀ i, e (Sum.inl i) ≤ a * R) ∧ (∀ i, E ≤ e (Sum.inr i)) := by
    refine ⟨Sum.elim (fun i => a * i) (fun i => a * (i + R) + E), ?_, ?_, ?_⟩
    · intro i' i hi
      obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i'
      obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective i
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have aux : ∀ s t : ℕ, s < t → a * s + a ≤ a * t := fun s t h =>
        Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
      have h2 := aux _ _ (Fin.lt_def.1 hi)
      rcases p with p | p <;> rcases q with q | q
      · simpa using h2
      · simp at h2 ⊢; omega
      · exfalso
        have h3 := Fin.lt_def.1 hi
        have h4 := q.2
        simp at h3; omega
      · simp at h2 ⊢; omega
    · intro i
      exact Nat.mul_le_mul_left a i.2.le
    · intro i
      exact Nat.le_add_left _ _
  obtain ⟨W₁, hW₁⟩ := ha e he0
  obtain ⟨N₁, hN₁⟩ := exists_levels O₀ ϖ₀ hϖ₀ l hl hl0 hlu I μ W₁
  obtain ⟨N₂, hN₂⟩ := exists_levels O ϖ hϖ l hl hl0' hlu' J v W₂
  obtain ⟨C, hC⟩ := (Set.finite_range (fun q => l ^ e q)).bddAbove
  have hC' : ∀ q, l ^ e q ≤ C := fun q => hC ⟨q, rfl⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (((C + W₁ + W₂ : ℕ) : ℝ) / ε)
  obtain ⟨M, hM, hMF⟩ := hW₁ (M₀ + E + (k₁ + C + 1 + (N₁ + N₂)))
  obtain ⟨B₁, hB₁, hb₁⟩ := hN₁ _ hMF
  obtain ⟨B₂, hB₂, hb₂⟩ := hN₂ (fun y => MvPolynomial.aeval
      (fun q => (1 + Polynomial.X : Polynomial O) ^ (l ^ e q) - 1) (f M y)) (fun y => by
    obtain ⟨h1, h2, u, n, h3, h4, h5⟩ := hf M (by omega) y
    exact hE e he1 he2 M (by omega) (v y) (hV ⟨y, rfl⟩) _ _ _ h1
      ((addVal_le_iff_not_dvd hϖ _ _).1 h2) u n h3 h4 h5)
  obtain ⟨k, hk, hkB⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := B₁ ∪ B₂) (t := Finset.Icc (k₁ + C + 1) (k₁ + C + 1 + (N₁ + N₂))) (by
      have := Finset.card_union_le B₁ B₂
      rw [Nat.card_Icc]; omega)
  rw [Finset.mem_Icc] at hk
  rw [Finset.mem_union, not_or] at hkB
  have hk1 : 1 ≤ k := by omega
  have hsm : ∀ c : ℕ, c ≤ C + W₁ + W₂ → (c : ℝ) / (Nat.totient (l ^ k) : ℝ) ≤ ε := by
    intro c hc
    have h1 : (k₁ : ℝ) ≤ Nat.totient (l ^ k) := by
      have := le_totient_pow hl hk1
      exact_mod_cast (by omega : k₁ ≤ Nat.totient (l ^ k))
    have h2 : (0 : ℝ) < Nat.totient (l ^ k) := by
      have := le_totient_pow hl hk1
      exact_mod_cast (by omega : 0 < Nat.totient (l ^ k))
    have h3 : (c : ℝ) ≤ ((C + W₁ + W₂ : ℕ) : ℝ) := by exact_mod_cast hc
    rw [div_le_iff₀ hε] at hk₁
    rw [div_le_iff₀ h2]
    nlinarith
  refine ⟨M, k, e, by omega, hk1, by omega, fun q => ⟨?_, ?_⟩, ?_⟩
  · have h1 : e q < l ^ e q := Nat.lt_pow_self hl.one_lt
    have := hC' q
    omega
  · have := hsm (l ^ e q) (by have := hC' q; omega)
    rwa [Nat.cast_pow] at this
  intro O' _ _ _ _ _ hinj ζ hζ
  constructor
  · intro x
    letI : Algebra O₀ O' := ((algebraMap O O').comp (algebraMap O₀ O)).toAlgebra
    haveI : IsScalarTower O₀ O O' := IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsLocalHom (algebraMap O₀ O') :=
      RingHom.isLocalHom_comp (algebraMap O O') (algebraMap O₀ O)
    have h := hb₁ k hk1 hkB.1 O' (hinj.comp hinj₀) ζ hζ x
    rw [aeval_subst] at h
    rw [MvPolynomial.aeval_map_algebraMap]
    exact ⟨h.1, h.2.trans (add_le_add le_rfl (hsm W₁ (by omega)))⟩
  · intro y
    have h := hb₂ k hk1 hkB.2 O' hinj ζ hζ y
    rw [aeval_subst] at h
    exact ⟨h.1, h.2.trans (add_le_add le_rfl (hsm W₂ (by omega)))⟩
end GlobalTheory.OrderEval
