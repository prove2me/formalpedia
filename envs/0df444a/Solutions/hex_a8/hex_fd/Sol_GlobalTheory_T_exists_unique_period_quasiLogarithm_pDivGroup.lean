-- Prove2me | solution 1 for GlobalTheory.T.exists_unique_period_quasiLogarithm_pDivGroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:34:12.823726+00:00
-- url     : https://prove2.me/submissions/0e0d8f74-a782-418c-bf8f-27ff985ba201

import Mathlib
import Definitions.hex_85.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroup
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePeriodQuasiLogarithmPDivGroupStatement
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_CEval_continuous_eval
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_CEval_dvd_of_smodEq
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_HasValCong_hasVal_sub_mem
import Theorems.hex_f9.hex_67.Thm_GlobalTheory_MapNMul_map_nmul
import Theorems.hex_0f.hex_d8.Thm_GlobalTheory_MapNMul_nmul_succ
import Theorems.hex_e1.hex_4a.Thm_GlobalTheory_NMul_ev_nmul
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_PDiv_kerIdeal_le_ker_iff
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_PDiv_map_mulBy
import Theorems.hex_00.hex_10.Thm_GlobalTheory_PSChain_pderiv_subst_chain
import Theorems.hex_34.hex_af.Thm_GlobalTheory_QLog_Chart_HasPeriod_unique
import Theorems.hex_e7.hex_f3.Thm_GlobalTheory_QLog_Chart_hasPeriod_iff
import Theorems.hex_64.hex_ab.Thm_GlobalTheory_QLog_HasVal_unique
import Theorems.hex_66.hex_65.Thm_GlobalTheory_QLog_In_top_iff
import Theorems.hex_4f.hex_8c.Thm_GlobalTheory_QLog_ValEx_cauchy
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_T_hasVal_subst_polynomial_eval
import Theorems.hex_0d.hex_0d.Thm_GlobalTheory_T_tail_subst_pAdically_small_of_integral_differential
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_coeff_prod_pow_of_embedding
import Theorems.hex_15.hex_da.Thm_GlobalTheory_hasVal_map_of_isEval
import Theorems.hex_1a.hex_25.Thm_GlobalTheory_mem_span_singleton_pow_smul_top_iff_exists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.MapNMul
theorem cc_subst {R : Type} [CommRing R] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h1 : f = (f - C (constantCoeff f)) + C (constantCoeff f) := by ring
  conv_lhs => rw [h1]
  rw [subst_add hs, map_add, constantCoeff_subst_eq_zero hs ha (by simp), subst_C, zero_add]
  simp
end GlobalTheory.MapNMul
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.MapNMul
theorem cc_nmul {R : Type} [CommRing R] {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hμ : ∀ i, constantCoeff (μ i) = 0) : ∀ (k : ℕ) (i : Fin d), constantCoeff (nmul μ k i) = 0 := by
  intro k
  induction k with
  | zero => intro i; simp [nmul]
  | succ k ih =>
    intro i
    rw [nmul_succ]
    simp only [op, at2]
    rw [cc_subst (fun s => by cases s <;> simp [ih]), hμ]
end GlobalTheory.MapNMul
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Tate
variable {G H K : PDivGroup p O} {B B' : Type} [CommRing B] [Algebra O B] [CommRing B']
  [Algebra O B']
namespace TateOver
end TateOver
end Tate
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory.PDiv
section Conv
variable {R A B C D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Bialgebra R A] [Bialgebra R B] [Bialgebra R C] [Bialgebra R D]
end Conv
end GlobalTheory.PDiv
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.QLog.ValLin
lemma eval_map_hom {σ Q Q' : Type} [CommRing Q] [CommRing Q'] (R : Q →+* Q') (x : σ → Q)
    (P : MvPolynomial σ Q) :
    R (MvPolynomial.eval x P) = MvPolynomial.eval (fun i => R (x i)) (MvPolynomial.map R P) := by
  rw [MvPolynomial.eval_map]
  show R (MvPolynomial.eval₂ (RingHom.id Q) x P) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
end GlobalTheory.QLog.ValLin
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.QLog.ValLin
theorem hasVal_add_smul_map : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B) (f g : MvPowerSeries σ Q) (q r : Q), HasVal p z f q → (HasVal p z g r → HasVal p z (f + g) (q + r)) ∧ (∀ c : Q, HasVal p z (c • f) (c * q)) ∧ ∀ (B' Q' : Type) [CommRing B'] [CommRing Q'] [Algebra B' Q'] (ρ : B →+* B') (R : Q →+* Q'), (∀ b, R (algebraMap B Q b) = algebraMap B' Q' (ρ b)) → HasVal p (fun i => ρ (z i)) (map R f) (R q) := by
  intro p _ B O Q _ _ _ _ θ hF σ _ _ z f g q r hf
  refine ⟨?_, ?_, ?_⟩
  · intro hg m
    obtain ⟨N₁, h₁⟩ := hf m
    obtain ⟨N₂, h₂⟩ := hg m
    refine ⟨max N₁ N₂, fun N' hN => ?_⟩
    obtain ⟨b₁, hb₁⟩ := h₁ N' (le_trans (le_max_left _ _) hN)
    obtain ⟨b₂, hb₂⟩ := h₂ N' (le_trans (le_max_right _ _) hN)
    refine ⟨b₁ + b₂, ?_⟩
    rw [map_add, map_add, mul_add, map_add, ← hb₁, ← hb₂]
    ring
  · intro c m
    obtain ⟨k, b₀, hk⟩ := hF.denom c
    obtain ⟨N, h⟩ := hf (m + k)
    refine ⟨N, fun N' hN => ?_⟩
    obtain ⟨b, hb⟩ := h N' hN
    refine ⟨b₀ * b, ?_⟩
    rw [map_smul, MvPolynomial.smul_eval]
    have e : c * q - c * MvPolynomial.eval (fun i => algebraMap B Q (z i))
        (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => N') f)
        = c * algebraMap B Q (p ^ (m + k) * b) := by rw [← hb]; ring
    rw [e]
    simp only [map_mul, map_pow, map_natCast] at hk ⊢
    rw [← hk]
    ring
  · intro B' Q' _ _ _ ρ R hR m
    obtain ⟨N, h⟩ := hf m
    refine ⟨N, fun N' hN => ?_⟩
    obtain ⟨b, hb⟩ := h N' hN
    refine ⟨ρ b, ?_⟩
    rw [trunc'_map]
    have := congrArg R hb
    rw [map_sub, eval_map_hom, hR] at this
    simp only [hR] at this
    rw [this]
    simp
end GlobalTheory.QLog.ValLin
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
open ValEx
theorem existsUnique_hasVal_of_dIn : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q]
    [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ]
    [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) →
    ∀ f : MvPowerSeries σ Q, DIn (⊤ : Ideal B) f → ∃! q : Q, HasVal p z f q := by
  intro p _ B O Q _ _ _ _ θ hF σ _ _ z hz f hf
  haveI := hF.complete
  have hI : ∀ (k : ℕ) (x : B), x ∈ ((Ideal.span {(p : B)}) ^ k • ⊤ : Submodule B B) ↔
      ∃ e, x = (p : B) ^ k * e := by
    intro k x
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨e, he⟩; exact ⟨e, by rw [← he, mul_comm]⟩
    · rintro ⟨e, he⟩; exact ⟨e, by rw [he, mul_comm]⟩
  choose M hM using cauchy p hF.unit_coprime z hz f hf
  set K : ℕ → ℕ := fun m => ∑ k ∈ Finset.range (m + 1), M k with hK
  have hMK : ∀ m, M m ≤ K m := fun m =>
    Finset.single_le_sum (fun k _ => Nat.zero_le (M k)) (Finset.mem_range.2 (Nat.lt_succ_self m))
  have hKmono : Monotone K := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))
  have h0 : ∀ n, psum z f (K n) - psum z f (K 0) ∈ img B p 0 := fun n =>
    hM 0 (K 0) (K n) (hMK 0) (hKmono (Nat.zero_le n))
  choose b hb using h0
  have hcau : ∀ {k n : ℕ}, k ≤ n →
      b k ≡ b n [SMOD ((Ideal.span {(p : B)}) ^ k • ⊤ : Submodule B B)] := by
    intro k n hkn
    rw [SModEq.sub_mem, hI]
    obtain ⟨e, he⟩ := hM k (K k) (K n) (hMK k) (hKmono hkn)
    refine ⟨-e, hF.inj ?_⟩
    have hbk := hb k
    have hbn := hb n
    simp only [pow_zero, one_mul, map_sub, map_mul, map_neg, map_pow, map_natCast] at hbk hbn he ⊢
    linear_combination hbn - hbk - he
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' b hcau
  have huniq : ∀ q1 q2, HasVal p z f q1 → HasVal p z f q2 → q1 = q2 := by
    intro q1 q2 h1 h2
    have hd : ∀ m, ∃ e : B, q1 - q2 = algebraMap B Q ((p : B) ^ m * e) := by
      intro m
      obtain ⟨N1, hN1⟩ := h1 m
      obtain ⟨N2, hN2⟩ := h2 m
      obtain ⟨e1, he1⟩ := hN1 (max N1 N2) (le_max_left _ _)
      obtain ⟨e2, he2⟩ := hN2 (max N1 N2) (le_max_right _ _)
      exact ⟨e1 - e2, by rw [mul_sub, map_sub, ← he1, ← he2]; ring⟩
    obtain ⟨c, hc⟩ := hd 0
    have hc0 : c = 0 := by
      refine IsHausdorff.haus' (I := Ideal.span {(p : B)}) c fun n => ?_
      rw [SModEq.sub_mem, sub_zero, hI]
      obtain ⟨e, he⟩ := hd n
      exact ⟨e, hF.inj (by rw [← he, hc, pow_zero, one_mul])⟩
    rw [← sub_eq_zero, hc, hc0, mul_zero, map_zero]
  have hq : HasVal p z f (psum z f (K 0) + algebraMap B Q L) := fun m => ⟨K m, fun N' hN' => by
    obtain ⟨e1, he1⟩ := (hI m _).1 (SModEq.sub_mem.1 (hL m))
    obtain ⟨e2, he2⟩ := hM m (K m) N' (hMK m) hN'
    have hbm := hb m
    have he1' := congrArg (algebraMap B Q) he1
    refine ⟨-e1 - e2, ?_⟩
    change psum z f (K 0) + algebraMap B Q L - psum z f N' = _
    simp only [pow_zero, one_mul, map_sub, map_mul, map_neg, map_pow, map_natCast] at hbm he1' he2 ⊢
    linear_combination -hbm - he1' - he2⟩
  exact ⟨_, hq, fun q' hq' => huniq _ _ hq' hq⟩
end GlobalTheory.QLog
end
end
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.QLog
theorem hasVal_subst : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ E : MvPowerSeries σ B →ₐ[B] B, IsEval p z E → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B) (f : MvPowerSeries τ Q) (q : Q), (∀ j, constantCoeff (u j) = 0) → DIn (⊤ : Ideal B) f → HasVal p (fun j => E (u j)) f q → HasVal p z (subst (up Q u) f) q := by
  intro p _ B O Q _ _ _ _ θ hF σ _ _ z hz E hE τ _ _ u f q hu hf hq
  intro m
  obtain ⟨M0, hM0⟩ := GlobalTheory.T.tail_subst_pAdically_small_of_integral_differential p B O Q θ hF σ z hz τ u f hu hf m
  obtain ⟨M1, hM1⟩ := hq m
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial τ Q, g = trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => max M0 M1) f := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ := GlobalTheory.T.hasVal_subst_polynomial_eval p B O Q θ hF σ z hz E hE τ u hu g m
  refine ⟨N2, fun N' hN' => ?_⟩
  obtain ⟨b1, hb1⟩ := hM1 (max M0 M1) (le_max_right _ _)
  obtain ⟨b2, hb2⟩ := hN2 N' hN'
  obtain ⟨b3, hb3⟩ := hM0 (max M0 M1) (le_max_left _ _) (Finsupp.equivFunOnFinite.symm fun _ => N')
  rw [← hg] at hb1 hb3
  have hs : HasSubst (up Q u) := hasSubst_of_constantCoeff_zero fun j => by
    simp [up, hu j]
  have hsplit : subst (up Q u) f = subst (up Q u) (g : MvPowerSeries τ Q) + subst (up Q u) (f - (g : MvPowerSeries τ Q)) := by
    rw [← subst_add hs]; congr 1; ring
  refine ⟨b1 + b2 - b3, ?_⟩
  rw [hsplit, map_add, map_add]
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast] at hb1 hb2 hb3 ⊢
  linear_combination hb1 + hb2 - hb3
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory
theorem coeff_subst_of_embedding {σ τ R : Type} [CommRing R] [Finite τ] (j : σ → τ)
    (hj : Function.Injective j)
    (a : τ → MvPowerSeries σ R) (ha : ∀ s, a (j s) = X s) (h0 : ∀ t, t ∉ Set.range j → a t = 0)
    (g : MvPowerSeries τ R) (α : σ →₀ ℕ) :
    coeff α (subst a g) = coeff (α.mapDomain j) g := by
  classical
  have hsub : HasSubst a := hasSubst_of_constantCoeff_zero (fun t => by
    by_cases ht : t ∈ Set.range j
    · obtain ⟨s, rfl⟩ := ht
      rw [ha]; exact constantCoeff_X s
    · rw [h0 t ht]; exact map_zero _)
  rw [coeff_subst hsub, finsum_eq_single _ (α.mapDomain j)]
  · rw [coeff_prod_pow_of_embedding j hj a ha h0, if_pos rfl, smul_eq_mul, mul_one]
  · intro d hd
    rw [coeff_prod_pow_of_embedding j hj a ha h0, if_neg hd, smul_zero]
end GlobalTheory
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory
theorem coeff_subst_restrict_sum {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (g : MvPowerSeries (ι ⊕ κ) R) :
    (∀ α : ι →₀ ℕ, coeff α (subst (Sum.elim (fun i => (X i : MvPowerSeries ι R)) (fun _ => 0)) g) =
      coeff (α.mapDomain Sum.inl) g) ∧
    (∀ α : κ →₀ ℕ, coeff α (subst (Sum.elim (fun _ => 0) (fun i => (X i : MvPowerSeries κ R))) g) =
      coeff (α.mapDomain Sum.inr) g) := by
  refine ⟨fun α => coeff_subst_of_embedding Sum.inl Sum.inl_injective _ (fun _ => rfl) ?_ g α,
    fun α => coeff_subst_of_embedding Sum.inr Sum.inr_injective _ (fun _ => rfl) ?_ g α⟩
  · rintro (i | k) h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  · rintro (i | k) h
    · rfl
    · exact absurd ⟨k, rfl⟩ h
end GlobalTheory
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma coeff_single_inr_eq_ite_of_add_id_of_symm {R : Type} [CommRing R] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hadd : ∀ k, subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R)
      (0 : Fin d → MvPowerSeries (Fin d) R)) (μ k) = X k)
    (hsymm : ∀ k, _root_.GlobalTheory.Katz.swap (μ k) = μ k) (k j : Fin d) :
    coeff (Finsupp.single (Sum.inr j) 1) (μ k) = if k = j then 1 else 0 := by
  have hS : HasSubst (Sum.elim (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun i => X (Sum.inl i))) :=
    hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp)
  have hE0 : HasSubst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R)) (fun i : Fin d => X i)) :=
    hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp)
  have h0 : subst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R)) (fun i : Fin d => X i)) (μ k) =
      X k := by
    rw [← hsymm k]
    unfold _root_.GlobalTheory.Katz.swap _root_.GlobalTheory.Katz.at2
    rw [subst_comp_subst_apply hS hE0]
    convert hadd k using 2
    funext x
    rcases x with x | x <;> simp [subst_X hE0]
  have h := (_root_.GlobalTheory.coeff_subst_restrict_sum (μ k)).2 (Finsupp.single j 1)
  rw [h0, Finsupp.mapDomain_single, coeff_X] at h
  rw [← h]
  by_cases hkj : k = j
  · subst hkj; simp
  · rw [if_neg, if_neg hkj]
    intro h'
    exact hkj (Finsupp.single_left_injective one_ne_zero h').symm
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma dIn_univ_of_forall_pderiv_integral {B Q : Type} [CommRing B] [CommRing Q]
    [Algebra B Q] {d : ℕ} (f : MvPowerSeries (Fin d) Q)
    (h : ∀ i, ∃ s : MvPowerSeries (Fin d) B, map (algebraMap B Q) s = pderiv Q i f) :
    _root_.GlobalTheory.QLog.DIn (⊤ : Ideal B) f := by
  intro α i
  obtain ⟨s, hs⟩ := h i
  by_cases hα : α i = 0
  · exact ⟨0, Submodule.mem_top, by simp [hα]⟩
  · obtain ⟨m, rfl⟩ : ∃ m, α = m + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, by
      ext j; by_cases hj : j = i <;> simp [Finsupp.single_apply, hj] <;> omega⟩
    refine ⟨coeff m s, Submodule.mem_top, ?_⟩
    have := congrArg (coeff m) hs
    rw [coeff_map, coeff_pderiv] at this
    rw [this]
    simp [mul_comm]
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma subst_at2_eq_subst_add_self_add_subst_cob1 {R : Type} [CommRing R] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (hμ : ∀ i, constantCoeff (μ i) = 0)
    (u : Fin d → MvPowerSeries (Fin d) R) (hu : ∀ i, constantCoeff (u i) = 0)
    (f : MvPowerSeries (Fin d) R) :
    subst (fun i => _root_.GlobalTheory.Katz.at2 (μ i) u X) f =
      subst u f + f + subst (Sum.elim u X) (_root_.GlobalTheory.Katz.cob1 μ f) := by
  have hE : HasSubst (Sum.elim u (X : Fin d → MvPowerSeries (Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp [hu])
  have hM : HasSubst μ := hasSubst_of_constantCoeff_zero hμ
  have hL : HasSubst (fun i : Fin d => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hR : HasSubst (fun i : Fin d => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  unfold _root_.GlobalTheory.Katz.at2
  rw [← subst_comp_subst_apply hM hE]
  unfold _root_.GlobalTheory.Katz.cob1 _root_.GlobalTheory.Katz.inL _root_.GlobalTheory.Katz.inR
  rw [subst_sub hE, subst_sub hE, subst_comp_subst_apply hL hE, subst_comp_subst_apply hR hE]
  simp only [subst_X hE, Sum.elim_inl, Sum.elim_inr]
  rw [subst_self]
  simp
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma exists_integral_defect_of_integral_cob1 {B Q : Type} [CommRing B] [CommRing Q]
    [Algebra B Q] {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
    (hμ : ∀ i, constantCoeff (μ i) = 0) {f : MvPowerSeries (Fin d) Q} (hf0 : constantCoeff f = 0)
    (hcob : _root_.GlobalTheory.QLog.In (⊤ : Ideal B)
      (_root_.GlobalTheory.Katz.cob1 (_root_.GlobalTheory.QLog.up Q μ) f)) (k : ℕ) :
    ∃ a, map (algebraMap B Q) a = _root_.GlobalTheory.QLog.defect μ k f := by
  obtain ⟨s, hs⟩ := (_root_.GlobalTheory.QLog.In.top_iff (B := B)).1 hcob
  have hμQ : ∀ i, constantCoeff (_root_.GlobalTheory.QLog.up Q μ i) = 0 := by
    intro i; simp [_root_.GlobalTheory.QLog.up, hμ i]
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    show _ = ((0 : ℕ) : Q) • f - subst _ f
    have h0 : _root_.GlobalTheory.QLog.up Q (_root_.GlobalTheory.QLog.nmul μ 0) = fun _ => 0 := by
      funext i; simp [_root_.GlobalTheory.QLog.up, _root_.GlobalTheory.QLog.nmul]
    rw [h0, show (fun _ : Fin d => (0 : MvPowerSeries (Fin d) Q)) = 0 from rfl,
      subst_zero_eq_C_constantCoeff, hf0]
    simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    have hk : ∀ i, constantCoeff (_root_.GlobalTheory.QLog.nmul μ k i) = 0 :=
      _root_.GlobalTheory.MapNMul.cc_nmul μ hμ k
    have hkQ : ∀ i, constantCoeff
        (_root_.GlobalTheory.QLog.up Q (_root_.GlobalTheory.QLog.nmul μ k) i) = 0 := by
      intro i; simp [_root_.GlobalTheory.QLog.up, hk i]
    have hEB : HasSubst (Sum.elim (_root_.GlobalTheory.QLog.nmul μ k)
        (X : Fin d → MvPowerSeries (Fin d) B)) :=
      hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp [hk])
    refine ⟨a - subst (Sum.elim (_root_.GlobalTheory.QLog.nmul μ k) X) s, ?_⟩
    have hfam : _root_.GlobalTheory.QLog.up Q (_root_.GlobalTheory.QLog.nmul μ (k + 1)) =
        fun i => _root_.GlobalTheory.Katz.at2 (_root_.GlobalTheory.QLog.up Q μ i)
          (_root_.GlobalTheory.QLog.up Q (_root_.GlobalTheory.QLog.nmul μ k)) X := by
      have hsucc : _root_.GlobalTheory.QLog.nmul μ (k + 1) =
          _root_.GlobalTheory.Katz.op μ (_root_.GlobalTheory.QLog.nmul μ k) X := by
        simp only [_root_.GlobalTheory.QLog.nmul, Function.iterate_succ_apply']
      funext i
      simp only [_root_.GlobalTheory.QLog.up, hsucc, _root_.GlobalTheory.Katz.op,
        _root_.GlobalTheory.Katz.at2]
      rw [map_subst (hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hk]))]
      congr 1
      funext j
      rcases j with j | j <;> simp [_root_.GlobalTheory.QLog.up]
    show _ = (((k + 1 : ℕ)) : Q) • f - subst _ f
    rw [hfam, subst_at2_eq_subst_add_self_add_subst_cob1 hμQ _ hkQ, ← hs, map_sub, ha, map_subst hEB]
    have : (fun j => map (algebraMap B Q) (Sum.elim (_root_.GlobalTheory.QLog.nmul μ k) X j)) =
        Sum.elim (_root_.GlobalTheory.QLog.up Q (_root_.GlobalTheory.QLog.nmul μ k)) X := by
      funext j; rcases j with j | j <;> simp [_root_.GlobalTheory.QLog.up]
    rw [this]
    show ((k : ℕ) : Q) • f - subst _ f - _ = _
    push_cast
    rw [add_smul, one_smul]
    ring
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma subst_pderiv_inr_cob1_eq_sum_sub_C {R : Type} [CommRing R] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (hμ : ∀ i, constantCoeff (μ i) = 0)
    (hadd : ∀ k, subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R)) (μ k) = X k)
    (f : MvPowerSeries (Fin d) R) (j : Fin d) :
    subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R))
        (pderiv R (Sum.inr j) (_root_.GlobalTheory.Katz.cob1 μ f)) =
      ∑ k, pderiv R k f * subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R))
        (pderiv R (Sum.inr j) (μ k)) - C (constantCoeff (pderiv R j f)) := by
  have hE : HasSubst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp)
  have hM : HasSubst μ := hasSubst_of_constantCoeff_zero hμ
  have hL : HasSubst (fun i : Fin d => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hR : HasSubst (fun i : Fin d => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  unfold _root_.GlobalTheory.Katz.cob1 _root_.GlobalTheory.Katz.inL _root_.GlobalTheory.Katz.inR
  rw [map_sub, map_sub, _root_.GlobalTheory.PSChain.pderiv_subst_chain μ hμ, _root_.GlobalTheory.PSChain.pderiv_subst_chain _ (by simp),
    _root_.GlobalTheory.PSChain.pderiv_subst_chain _ (by simp)]
  have hs1 : ∀ x : Fin d, ((Pi.single (Sum.inr j) (1 : MvPowerSeries (Fin d ⊕ Fin d) R) :
      Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (Sum.inl x)) = 0 := fun x => by simp [Pi.single_apply]
  have hs2 : ∀ x : Fin d, ((Pi.single (Sum.inr j) (1 : MvPowerSeries (Fin d ⊕ Fin d) R) :
      Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (Sum.inr x)) = if x = j then 1 else 0 := fun x => by simp [Pi.single_apply]
  simp only [pderiv_X, hs1, hs2]
  rw [← coe_substAlgHom hE]
  simp only [map_sub, map_sum, map_mul, map_zero, mul_zero, Finset.sum_const_zero, sub_zero,
    apply_ite, map_one, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [coe_substAlgHom]
  have h1 : (fun s => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R)) (μ s)) = X :=
    funext hadd
  have h2 : (fun s => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R) (0 : Fin d → MvPowerSeries (Fin d) R))
      (X (Sum.inr s) : MvPowerSeries (Fin d ⊕ Fin d) R)) = 0 := by
    funext s; simp [subst_X hE]
  simp only [subst_comp_subst_apply hM hE, subst_comp_subst_apply hR hE, h1, h2, subst_self,
    id_eq, subst_zero_eq_C_constantCoeff]
  congr 1
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma exists_integral_pderiv_of_integral_cob1_lin {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : ∀ i, constantCoeff (μ i) = 0)
    (hadd : ∀ k, subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) B)
      (0 : Fin d → MvPowerSeries (Fin d) B)) (μ k) = X k)
    (hδ : ∀ k j, coeff (Finsupp.single (Sum.inr j) 1) (μ k) = if k = j then 1 else 0)
    {f : MvPowerSeries (Fin d) Q}
    (hlin : ∀ i, ∃ b, _root_.GlobalTheory.Katz.lin f i = algebraMap B Q b)
    (s : MvPowerSeries (Fin d ⊕ Fin d) B)
    (hs : map (algebraMap B Q) s =
      _root_.GlobalTheory.Katz.cob1 (_root_.GlobalTheory.QLog.up Q μ) f) (i : Fin d) :
    ∃ g, map (algebraMap B Q) g = pderiv Q i f := by
  classical
  choose b hb using hlin
  set EB := Sum.elim (X : Fin d → MvPowerSeries (Fin d) B) (0 : Fin d → MvPowerSeries (Fin d) B)
  set EQ := Sum.elim (X : Fin d → MvPowerSeries (Fin d) Q) (0 : Fin d → MvPowerSeries (Fin d) Q)
  have hEB : HasSubst EB := hasSubst_of_constantCoeff_zero (by rintro (i | i) <;> simp [EB])
  have hEmap : (fun x => map (algebraMap B Q) (EB x)) = EQ := by
    funext x; rcases x with x | x <;> simp [EB, EQ]
  have hpm : ∀ {σ : Type} (g : MvPowerSeries σ B) (k : σ),
      pderiv Q k (map (algebraMap B Q) g) = map (algebraMap B Q) (pderiv B k g) := by
    intro σ g k; ext n; simp [coeff_pderiv]
  have hsm : ∀ g : MvPowerSeries (Fin d ⊕ Fin d) B,
      subst EQ (map (algebraMap B Q) g) = map (algebraMap B Q) (subst EB g) := by
    intro g; rw [map_subst hEB, hEmap]
  let M : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) B) :=
    fun k j => subst EB (pderiv B (Sum.inr j) (μ k))
  let w : Fin d → MvPowerSeries (Fin d) B := fun j => subst EB (pderiv B (Sum.inr j) s) + C (b j)
  have hμQ : ∀ k, constantCoeff (_root_.GlobalTheory.QLog.up Q μ k) = 0 := by
    intro k; simp [_root_.GlobalTheory.QLog.up, hμ k]
  have haddQ : ∀ k, subst EQ (_root_.GlobalTheory.QLog.up Q μ k) = X k := by
    intro k; simp only [_root_.GlobalTheory.QLog.up]; rw [hsm, hadd]; simp
  have hrow : ∀ j, ∑ k, pderiv Q k f * map (algebraMap B Q) (M k j) = map (algebraMap B Q) (w j) := by
    intro j
    have h := subst_pderiv_inr_cob1_eq_sum_sub_C hμQ haddQ f j
    rw [← hs, hpm, hsm] at h
    have hc : (C (constantCoeff (pderiv Q j f)) : MvPowerSeries (Fin d) Q) =
        map (algebraMap B Q) (C (b j) : MvPowerSeries (Fin d) B) := by
      have hcc : constantCoeff (pderiv Q j f) = algebraMap B Q (b j) := by
        rw [← hb j, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
        simp [_root_.GlobalTheory.Katz.lin]
      rw [hcc, map_C]
    simp only [M, w, map_add, ← hsm, ← hpm]
    simp only [_root_.GlobalTheory.QLog.up] at h
    rw [← hc, hpm s, hsm, h, sub_add_cancel]
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    have : (constantCoeff).mapMatrix M = 1 := by
      ext k j
      show constantCoeff (subst EB (pderiv B (Sum.inr j) (μ k))) = (1 : Matrix (Fin d) (Fin d) B) k j
      rw [Matrix.one_apply, ← coeff_zero_eq_constantCoeff_apply,
        show EB = Sum.elim (fun i => X i) (fun _ => 0) from rfl,
        (_root_.GlobalTheory.coeff_subst_restrict_sum (pderiv B (Sum.inr j) (μ k))).1 0]
      simp [coeff_pderiv, hδ]
    rw [this, Matrix.det_one]
    exact isUnit_one
  have hMN := Matrix.mul_nonsing_inv M hdet
  refine ⟨∑ j, w j * M⁻¹ j i, ?_⟩
  calc map (algebraMap B Q) (∑ j, w j * M⁻¹ j i)
      = ∑ j, (∑ k, pderiv Q k f * map (algebraMap B Q) (M k j)) *
          map (algebraMap B Q) (M⁻¹ j i) := by simp [map_sum, hrow]
    _ = ∑ k, pderiv Q k f * map (algebraMap B Q) ((M * M⁻¹) k i) := by
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = pderiv Q i f := by
        rw [hMN]; simp [Matrix.one_apply]
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
private lemma theta_eval_eq_tate_pt_ev_of_isEval {p : ℕ} {O B : Type} [CommRing O] [CommRing B]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : B)}) B]
    {G : _root_.GlobalTheory.PDivGroup p O} {d : ℕ} (c : _root_.GlobalTheory.QLog.Chart G d) (θ : B →+* O)
    (t : G.Tate) (n : ℕ) (z : Fin d → B) (hz : ∀ i, ∃ N, (p : B) ∣ z i ^ N)
    (E : MvPowerSeries (Fin d) B →ₐ[B] B) (hE : _root_.GlobalTheory.QLog.IsEval p z E)
    (hθz : ∀ i, θ (z i) = t.pt n (c.x n i)) (s : MvPowerSeries (Fin d) B) :
    θ (E s) = t.pt n (c.ev n (map θ s)) := by
  have hE' : _root_.GlobalTheory.QLog.IsEval p (fun i => θ (z i))
      (((t.pt n).comp (c.ev n)) : MvPowerSeries (Fin d) O →ₐ[O] O) := by
    refine ⟨fun i => ?_, fun m => ?_⟩
    · simp [hθz, (c.isEval n).1 i]
    · obtain ⟨N, hN⟩ := (c.isEval n).2 m
      refine ⟨N, fun g hg => ?_⟩
      have := map_dvd (t.pt n) (hN g hg)
      simpa using this
  exact ((_root_.GlobalTheory.CEval.continuous_eval p B B (Fin d) z hz).2 E hE).2.2
    O O θ θ _ (fun b => by simp) hE' s
end GlobalTheory.PeriodExists
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodExists
open MvPowerSeries
theorem _root_.GlobalTheory.PeriodExists.main : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : _root_.GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε), ∀ F : _root_.GlobalTheory.QLog.BFrame ε, ∀ (G : _root_.GlobalTheory.PDivGroup p O) (d : ℕ) (c : _root_.GlobalTheory.QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), _root_.GlobalTheory.QLog.IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate), _root_.GlobalTheory.QLog.QL μ' ⊤ f → ∃! y : F.B, c.HasPeriod F.θ t f y := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F G d c μ' hlift hmap f t hf
  have hex : ∃ y, c.HasPeriod F.θ t f y := by
    classical
    have hF := F.frame
    haveI : IsAdicComplete (Ideal.span {(p : F.B)}) F.B :=
      hF.complete
    obtain ⟨hf0, hlin, hcob⟩ := hf
    have hD : _root_.GlobalTheory.QLog.DIn (⊤ : Ideal F.B) f := by
      obtain ⟨s, hs⟩ := (_root_.GlobalTheory.QLog.In.top_iff
        (B := F.B)).1 hcob
      have hadd : ∀ k, subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) F.B)
          (0 : Fin d → MvPowerSeries (Fin d) F.B)) (μ' k) = X k := fun k =>
        congrFun hlift.unit k
      exact dIn_univ_of_forall_pderiv_integral f (fun i =>
        exists_integral_pderiv_of_integral_cob1_lin hlift.const hadd
          (coeff_single_inr_eq_ite_of_add_id_of_symm hadd hlift.comm)
          (fun i => by obtain ⟨b, -, hb⟩ := hlin i; exact ⟨b, hb⟩) s hs i)
    have hμ0 := hlift.const
    obtain ⟨a, ha⟩ := exists_integral_defect_of_integral_cob1 hμ0 hf0 hcob p
    let IsLift : ℕ → (Fin d → F.B) → Prop := fun n z =>
      ∀ i, F.θ (z i) = t.pt n (c.x n i)
    have hnil : ∀ n z, IsLift n z → ∀ i, ∃ N, (p : F.B) ∣ z i ^ N := by
      intro n z hz i
      obtain ⟨N, o, ho⟩ := c.nil n i
      obtain ⟨b, hb⟩ := hF.surj (t.pt n o)
      obtain ⟨y, -, hy⟩ := hF.pd (z i ^ N - p * b) (by
        rw [map_sub, map_pow, hz i, map_mul, map_natCast, hb, ← map_pow, ho, map_mul,
          map_natCast, sub_self])
      refine ⟨N * p, ?_⟩
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, pow_mul, map_pow]
      have he : Ideal.Quotient.mk (Ideal.span {(p : F.B)}) (z i ^ N) =
          Ideal.Quotient.mk _ (z i ^ N - p * b) := by
        rw [Ideal.Quotient.eq]
        simp [Ideal.mem_span_singleton]
      rw [he, ← map_pow, hy, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hdiff : ∀ n z z' q q', IsLift n z → IsLift n z' → _root_.GlobalTheory.QLog.HasVal p z f q →
        _root_.GlobalTheory.QLog.HasVal p z' f q' → ∃ b, q - q' = algebraMap F.B F.Q b := by
      intro n z z' q q' hz hz' hq hq'
      obtain ⟨b, -, b', h⟩ := _root_.GlobalTheory.HasValCong.hasVal_sub_mem p _ O _ _ hF _ z
        (hnil n z hz) (RingHom.ker F.θ) (fun x hx => by
          obtain ⟨y, hy, hxy⟩ := hF.pd x hx
          exact ⟨y, hy, hxy⟩) z' f q q' (fun i => by simp [RingHom.mem_ker, hz i, hz' i]) hD hq hq' 0
      exact ⟨b + (p : F.B) ^ 0 * b', h⟩
    have hdesc : ∀ n z q, IsLift (n + 1) z → _root_.GlobalTheory.QLog.HasVal p z f q →
        ∃ z', IsLift n z' ∧ ∃ q', _root_.GlobalTheory.QLog.HasVal p z' f q' ∧
          ∃ b, (p : F.Q) * q - q' = algebraMap F.B F.Q b := by
      intro n z q hz hq
      have hzn := hnil _ z hz
      obtain ⟨E, hE⟩ := ((_root_.GlobalTheory.CEval.continuous_eval p
        F.B F.B (Fin d) z hzn).1).exists
      have hk := _root_.GlobalTheory.MapNMul.cc_nmul μ' hμ0 p
      have hw : IsLift n (fun i => E (_root_.GlobalTheory.QLog.nmul μ' p i)) := by
        intro i
        rw [theta_eval_eq_tate_pt_ev_of_isEval c F.θ t (n + 1) z hzn E hE hz,
          _root_.GlobalTheory.MapNMul.map_nmul _ _ _ _ _ hμ0]
        have hμc : (fun j => map F.θ (μ' j)) = c.μ := funext hmap
        rw [hμc, _root_.GlobalTheory.NMul.ev_nmul p C v O hv G d c,
          ← G.mulP_res, c.res,
          _root_.GlobalTheory.PDivGroup.TateOver.pt_mulP]
      obtain ⟨q', hq'⟩ := (_root_.GlobalTheory.QLog.existsUnique_hasVal_of_dIn p _ O _ _ hF _ _
        (hnil n _ hw) f hD).exists
      refine ⟨_, hw, q', hq', E a, ?_⟩
      have h1 := _root_.GlobalTheory.QLog.hasVal_subst p _ O _ _ hF _ z hzn E hE _
        (_root_.GlobalTheory.QLog.nmul μ' p) f q' hk hD hq'
      have h2 := _root_.GlobalTheory.hasVal_map_of_isEval p _ O _ _ hF _ z hzn E hE a
      have h3 := ((_root_.GlobalTheory.QLog.ValLin.hasVal_add_smul_map p _ O _ _ hF _ z _ _ _ _ h2).1 h1)
      have h4 := (_root_.GlobalTheory.QLog.ValLin.hasVal_add_smul_map p _ O _ _ hF _ z f 0 q 0 hq).2.1
        (p : F.Q)
      have hser : map (algebraMap F.B F.Q) a +
          subst (_root_.GlobalTheory.QLog.up F.Q
            (_root_.GlobalTheory.QLog.nmul μ' p)) f = (p : F.Q) • f := by
        rw [ha]; unfold _root_.GlobalTheory.QLog.defect; ring
      rw [hser] at h3
      rw [_root_.GlobalTheory.QLog.HasVal.unique hF h4 h3]
      ring
    have hint : ∀ n z q, IsLift n z → _root_.GlobalTheory.QLog.HasVal p z f q →
        ∃ b, (p : F.Q) ^ n * q = algebraMap F.B F.Q b := by
      intro n
      induction n with
      | zero =>
        intro z q hz hq
        have hx0 : ∀ i, t.pt 0 (c.x 0 i) = 0 := by
          intro i
          have h := G.mulBy_pow_self 0 (c.x 0 i)
          rw [pow_zero] at h
          unfold _root_.GlobalTheory.PDiv.mulBy at h
          simp at h
          rw [h, c.aug]
          simp
        have h0 : IsLift 0 0 := fun i => by simp [hx0]
        have hv0 : _root_.GlobalTheory.QLog.HasVal p (0 : Fin d → F.B) f 0 := by
          intro m
          refine ⟨0, fun N' _ => ⟨0, ?_⟩⟩
          simp only [Pi.zero_apply, map_zero, mul_zero, zero_sub, neg_eq_zero]
          rw [show (fun _ : Fin d => (0 : F.Q)) = 0 from rfl, MvPolynomial.eval_zero]
          show MvPolynomial.coeff 0 _ = 0
          rw [coeff_trunc']
          simp [hf0]
        obtain ⟨b, hb⟩ := hdiff 0 z 0 q 0 hz h0 hq hv0
        exact ⟨b, by simpa using hb⟩
      | succ n ih =>
        intro z q hz hq
        obtain ⟨z', hz', q', hq', b, hb⟩ := hdesc n z q hz hq
        obtain ⟨b', hb'⟩ := ih z' q' hz' hq'
        refine ⟨(p : F.B) ^ n * b + b', ?_⟩
        rw [map_add, map_mul, map_pow, map_natCast, ← hb, ← hb']
        ring
    have hlift_ex : ∀ n, ∃ z, IsLift n z := fun n =>
      ⟨fun i => (hF.surj (t.pt n (c.x n i))).choose,
        fun i => (hF.surj _).choose_spec⟩
    choose z hz using hlift_ex
    have hq_ex : ∀ n, ∃ q, _root_.GlobalTheory.QLog.HasVal p (z n) f q := fun n =>
      (_root_.GlobalTheory.QLog.existsUnique_hasVal_of_dIn p _ O _ _ hF _ (z n)
        (hnil n _ (hz n)) f hD).exists
    choose q hq using hq_ex
    choose r hr using fun n => hint n (z n) (q n) (hz n) (hq n)
    have hstep : ∀ n, (p : F.B) ^ n ∣ r (n + 1) - r n := by
      intro n
      obtain ⟨z', hz', q', hq', b, hb⟩ := hdesc n (z (n + 1)) (q (n + 1)) (hz _) (hq _)
      obtain ⟨b', hb'⟩ := hdiff n z' (z n) q' (q n) hz' (hz n) hq' (hq n)
      refine ⟨b + b', hF.inj ?_⟩
      rw [map_sub, ← hr, ← hr, map_mul, map_pow, map_natCast, map_add, ← hb, ← hb']
      ring
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → r m ≡ r n
        [SMOD (Ideal.span {(p : F.B)} ^ m • ⊤ : Submodule F.B F.B)] := by
      intro m n hmn
      have hdvd : (p : F.B) ^ m ∣ r n - r m := by
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ n hmn ih =>
          have := (pow_dvd_pow (p : F.B) hmn).trans (hstep n)
          have h := dvd_add this ih
          rwa [sub_add_sub_cancel] at h
      obtain ⟨g, hg⟩ := hdvd
      rw [SModEq.sub_mem, _root_.GlobalTheory.mem_span_singleton_pow_smul_top_iff_exists]
      exact ⟨-g, by rw [smul_eq_mul, mul_neg, ← hg]; ring⟩
    obtain ⟨y, hy⟩ := IsPrecomplete.prec' r hcauchy
    refine ⟨y, (c.hasPeriod_iff hF t f y).2 ?_⟩
    intro n w hw
    obtain ⟨qw, hqw⟩ := (_root_.GlobalTheory.QLog.existsUnique_hasVal_of_dIn p _ O _ _ hF _ w
      (hnil n _ hw) f hD).exists
    refine ⟨qw, hqw, ?_⟩
    obtain ⟨e, he⟩ := hdiff n w (z n) qw (q n) hw (hz n) hqw (hq n)
    obtain ⟨g, hg⟩ := _root_.GlobalTheory.CEval.dvd_of_smodEq p n (hy n)
    refine ⟨g + e, ?_⟩
    have hrn : r n = y + (p : F.B) ^ n * g := by rw [← hg]; ring
    have hqw' : qw = q n + algebraMap F.B F.Q e := by
      rw [← he]; ring
    rw [hqw', mul_add, hr n, hrn]
    simp only [map_add, map_mul, map_pow, map_natCast]
    ring
  obtain ⟨y, hy⟩ := hex
  exact ⟨y, hy, fun y' hy' =>
    _root_.GlobalTheory.QLog.Chart.HasPeriod.unique
      F.frame hy' hy⟩
end GlobalTheory.PeriodExists
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate), QL μ' ⊤ f → ∃! y : F.B, c.HasPeriod F.θ t f y := by
  first | exact @GlobalTheory.PeriodExists.main | exact GlobalTheory.PeriodExists.main | (intros; apply GlobalTheory.PeriodExists.main <;> assumption)
