-- Prove2me | solution 1 for GlobalTheory.OrderEval.exists_low_coeff_of_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:57.901883+00:00
-- url     : https://prove2.me/submissions/e3100af4-6348-4ae3-a609-afb604ffbab5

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
import Theorems.hex_fd.hex_b1.Thm_GlobalTheory_OrderEval_degree_le_weight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_3b.Thm_GlobalTheory_T_exists_least_weight_exponent
import Theorems.hex_e0.hex_53.Thm_GlobalTheory_T_not_dvd_coeff_aeval_one_add_X_pow_sub_one
import Theorems.hex_75.hex_f9.Thm_P2M_GlobalTheory_T_exists_limit_family_of_finite_coefficients__30b8e32805e7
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
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (l : ℕ) (hl : l.Prime) (hd : ϖ ∣ (l : O))
    (σ : Type) [Fintype σ] (ρ : ℕ) (τ : Fin ρ ≃ σ) (D M₀ : ℕ) (I : Type) [Finite I] (μ : I → ℕ)
    (F : ℕ → I → MvPolynomial σ O)
    (hF : ∀ M, M₀ ≤ M → ∀ x, ∃ m : σ →₀ ℕ, m.degree ≤ D ∧ ¬ ϖ ^ (μ x + 1) ∣ (F M x).coeff m) :
    ∃ a : ℕ, ∀ e : σ → ℕ, (∀ i' i : Fin ρ, i' < i → e (τ i') + a ≤ e (τ i)) →
      ∃ W : ℕ, ∀ M₁, ∃ M, M₁ ≤ M ∧ ∀ x, ∃ w ≤ W, ¬ ϖ ^ (μ x + 1) ∣
        (MvPolynomial.aeval (fun q => (1 + Polynomial.X : Polynomial O) ^ (l ^ e q) - 1)
          (F M x)).coeff w := by
  classical
  obtain ⟨K, hK⟩ := (Set.finite_range μ).bddAbove
  have hK' : ∀ x, μ x ≤ K := fun x => hK ⟨x, rfl⟩
  obtain ⟨G₀, hG₀⟩ := GlobalTheory.T.exists_limit_family_of_finite_coefficients' σ I (Fin (K + 2) → Prop)
    (fun M x m j => ϖ ^ (j : ℕ) ∣ (F M x).coeff m)
  obtain ⟨G, hG⟩ : ∃ G : I → (σ →₀ ℕ) → ℕ → Prop, ∀ N M₁ : ℕ, ∃ M, M₁ ≤ M ∧ ∀ x m,
      m.degree ≤ N → ∀ j, j ≤ K + 1 → (ϖ ^ j ∣ (F M x).coeff m ↔ G x m j) := by
    refine ⟨fun x m j => ∀ h : j < K + 2, G₀ x m ⟨j, h⟩, fun N M₁ => ?_⟩
    obtain ⟨M, hM, h⟩ := hG₀ N M₁
    refine ⟨M, hM, fun x m hm j hj => ?_⟩
    have h2 := h x m hm
    constructor
    · intro h3 h4
      rw [← h2]; exact h3
    · intro h3
      have h4 := h3 (by omega)
      rw [← h2] at h4; exact h4
  have ex0 : ∀ x, ∃ m, ¬ G x m (μ x + 1) := by
    intro x
    obtain ⟨M, hM, h⟩ := hG D M₀
    obtain ⟨m, hm, h2⟩ := hF M hM x
    exact ⟨m, fun h3 => h2 ((h x m hm _ (by have := hK' x; omega)).2 h3)⟩
  have ex : ∀ x, ∃ j, ∃ m, ¬ G x m (j + 1) := fun x => ⟨μ x, ex0 x⟩
  have hν : ∀ x, Nat.find (ex x) ≤ μ x := fun x => Nat.find_min' _ (ex0 x)
  have hS : ∀ x, ∃ m₀ : σ →₀ ℕ, ¬ G x m₀ (Nat.find (ex x) + 1) ∧ ∀ c : σ → ℕ,
      (∀ i, ∑ i' ∈ Finset.Iio i, m₀ (τ i') * c (τ i') < c (τ i)) → ∀ m : σ →₀ ℕ,
      ¬ G x m (Nat.find (ex x) + 1) → m ≠ m₀ → ∑ q, m₀ q * c q < ∑ q, m q * c q := by
    intro x
    obtain ⟨m1, hm1⟩ := Nat.find_spec (ex x)
    obtain ⟨m, ⟨m₀, hm₀, rfl⟩, h⟩ := GlobalTheory.T.exists_least_weight_exponent ρ
      {a | ∃ m : σ →₀ ℕ, ¬ G x m (Nat.find (ex x) + 1) ∧ (fun i => m (τ i)) = a}
      ⟨_, m1, hm1, rfl⟩
    refine ⟨m₀, hm₀, fun c hc m hm hne => ?_⟩
    have h2 := h (fun i => c (τ i)) hc (fun i => m (τ i)) ⟨m, hm, rfl⟩ (by
      intro h3
      apply hne
      ext q
      simpa using congrFun h3 (τ.symm q))
    rw [← τ.sum_comp (fun q => m₀ q * c q), ← τ.sum_comp (fun q => m q * c q)]
    exact h2
  choose m₀ hm₀ hmin using hS
  obtain ⟨B, hB⟩ := (Set.finite_range (fun p : I × σ => m₀ p.1 p.2)).bddAbove
  have hB' : ∀ x q, m₀ x q ≤ B := fun x q => hB ⟨(x, q), rfl⟩
  refine ⟨ρ * B, fun e he => ?_⟩
  obtain ⟨W, hW⟩ := (Set.finite_range (fun x => ∑ q, m₀ x q * l ^ e q)).bddAbove
  have hW' : ∀ x, ∑ q, m₀ x q * l ^ e q ≤ W := fun x => hW ⟨x, rfl⟩
  refine ⟨W, fun M₁ => ?_⟩
  obtain ⟨M, hM, h⟩ := hG W M₁
  refine ⟨M, hM, fun x => ⟨_, hW' x, ?_⟩⟩
  have hc : ∀ i, ∑ i' ∈ Finset.Iio i, m₀ x (τ i') * l ^ e (τ i') < l ^ e (τ i) := by
    intro i
    have h1 : (∑ i' ∈ Finset.Iio i, m₀ x (τ i') * l ^ e (τ i')) * l ^ (ρ * B)
        ≤ ρ * B * l ^ e (τ i) := by
      rw [Finset.sum_mul]
      calc _ ≤ (Finset.Iio i).card • (B * l ^ e (τ i)) := by
            apply Finset.sum_le_card_nsmul
            intro i' hi'
            rw [mul_assoc, ← pow_add]
            exact Nat.mul_le_mul (hB' _ _)
              (Nat.pow_le_pow_right hl.pos (he i' i (Finset.mem_Iio.1 hi')))
        _ ≤ _ := by
            rw [smul_eq_mul, mul_assoc]
            apply Nat.mul_le_mul_right
            simpa using (Finset.card_le_univ (Finset.Iio i))
    have h2 : ρ * B < l ^ (ρ * B) := Nat.lt_pow_self hl.one_lt
    have h3 : 0 < l ^ e (τ i) := pow_pos hl.pos _
    apply lt_of_mul_lt_mul_right (a := l ^ (ρ * B)) _ (Nat.zero_le _)
    calc _ ≤ _ := h1
      _ < l ^ (ρ * B) * l ^ e (τ i) := Nat.mul_lt_mul_of_pos_right h2 h3
      _ = _ := mul_comm _ _
  have hx := hK' x
  have hνx := hν x
  have key := GlobalTheory.T.not_dvd_coeff_aeval_one_add_X_pow_sub_one O ϖ hϖ σ l (Nat.find (ex x)) hl hd (F M x) e (m₀ x) ?_ ?_ ?_
  · exact fun h5 => key ((pow_dvd_pow ϖ (by omega)).trans h5)
  · intro m hm
    rcases Nat.eq_zero_or_pos (Nat.find (ex x)) with h0 | h0
    · rw [h0]; simp
    · have h6 := Nat.find_min (ex x) (m := Nat.find (ex x) - 1) (by omega)
      rw [h x m (hm.trans (hW' x)) _ (by omega)]
      by_contra h7
      exact h6 ⟨m, by rwa [Nat.sub_add_cancel h0]⟩
  · rw [h x _ ((degree_le_weight hl.pos e _).trans (hW' x)) _ (by omega)]
    exact hm₀ x
  · intro m hne hm
    rw [h x _ ((degree_le_weight hl.pos e _).trans (hm.trans (hW' x))) _ (by omega)]
    by_contra h7
    exact absurd (hmin x (fun q => l ^ e q) hc m h7 hne) (not_lt.2 hm)
end GlobalTheory.OrderEval
