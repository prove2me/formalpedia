-- Prove2me | solution 1 for GlobalTheory.T.quasiLogarithm_period_frobenius_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:04:17.028314+00:00
-- url     : https://prove2.me/submissions/00fc461b-fb69-4d44-a70a-42f4d858ccb0

import Mathlib
import Definitions.hex_d3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodFrobeniusTwist
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodFrobeniusTwistStatement
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_CEval_continuous_eval
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_HasValCong_hasVal_sub_mem
import Theorems.hex_b8.hex_36.Thm_GlobalTheory_InvSolve_solve
import Theorems.hex_00.hex_10.Thm_GlobalTheory_PSChain_pderiv_subst_chain
import Theorems.hex_e7.hex_f3.Thm_GlobalTheory_QLog_Chart_hasPeriod_iff
import Theorems.hex_4f.hex_8c.Thm_GlobalTheory_QLog_ValEx_cauchy
import Theorems.hex_65.hex_c7.Thm_GlobalTheory_T_add_mul_le_of_pow_le_of_large
import Theorems.hex_9d.hex_af.Thm_GlobalTheory_T_coeff_finsuppProd_constFree_eq_zero_of_degree_lt
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_T_hasVal_subst_polynomial_eval
import Theorems.hex_c5.hex_d5.Thm_GlobalTheory_T_mvPowerSeries_eval_trunc_subst_eq_sum
import Theorems.hex_46.hex_b8.Thm_GlobalTheory_T_pow_dvd_eval_trunc_of_high_order
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_coeff_prod_pow_of_embedding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
theorem GlobalTheory.tail_subst_small : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B) (f : MvPowerSeries τ Q), (∀ j, constantCoeff (u j) = 0) → DIn (⊤ : Ideal B) f → ∀ m : ℕ, ∃ M0 : ℕ, ∀ M ≥ M0, ∀ n : σ →₀ ℕ, ∃ b : B, MvPolynomial.eval (fun i => algebraMap B Q (z i)) (trunc' Q n (subst (up Q u) (f - (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => M) f : MvPowerSeries τ Q)))) = algebraMap B Q (p ^ m * b) := by
  intro p hp B O Q _ _ _ _ θ hF σ _ _ z hz τ _ _ u f hu hD m
  have hpr : p.Prime := hp.out
  obtain ⟨L, hL⟩ := GlobalTheory.T.pow_dvd_eval_trunc_of_high_order p B σ z hz
  obtain ⟨M0, hM0⟩ := GlobalTheory.T.add_mul_le_of_pow_le_of_large p L m hpr.two_le
  refine ⟨M0, fun M hM n => ?_⟩
  set g : MvPowerSeries τ Q := f - (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => M) f : MvPowerSeries τ Q) with hg
  have hfin := Finsupp.finite_of_degree_le (σ := τ) n.degree
  rw [GlobalTheory.T.mvPowerSeries_eval_trunc_subst_eq_sum B Q σ τ z u hu g n hfin.toFinset (fun α hα => by simpa using hα)]

  have key : ∀ α : τ →₀ ℕ, ∃ b : B, coeff α g * algebraMap B Q (MvPolynomial.eval z
      (trunc' B n (α.prod fun j e => u j ^ e))) = algebraMap B Q (p ^ m * b) := by
    intro α
    by_cases hα : α ≤ Finsupp.equivFunOnFinite.symm fun _ => M
    · refine ⟨0, ?_⟩
      have : coeff α g = 0 := by
        simp [hg, coeff_trunc', hα]
      simp [this]
    · have hcg : coeff α g = coeff α f := by
        simp [hg, coeff_trunc', hα]
      rw [hcg]
      obtain ⟨i, hi⟩ : ∃ i, M < α i := by
        by_contra h
        push_neg at h
        exact hα (fun i => by simpa using h i)
      obtain ⟨b, -, hb⟩ := hD α i
      obtain ⟨v, n', hn', hdec⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := α i) (by omega) p hpr.one_lt.ne'
      have hcop : Nat.Coprime n' p := ((Nat.Prime.coprime_iff_not_dvd hpr).2 hn').symm
      obtain ⟨w, hw⟩ := (hF.unit_coprime n' hcop).exists_right_inv
      have hn'pos : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hdec; omega)
      have hpv : p ^ v ≤ α.degree := by
        have : p ^ v ≤ α i := by rw [hdec]; exact Nat.le_mul_of_pos_right _ hn'pos
        exact this.trans (Finsupp.le_degree i α)
      have hdeg : (v + m) * L ≤ α.degree :=
        hM0 α.degree v (by have := Finsupp.le_degree i α; omega) hpv
      obtain ⟨c, hc⟩ := hL (v + m) (α.prod fun j e => u j ^ e) (fun β hβ =>
        GlobalTheory.T.coeff_finsuppProd_constFree_eq_zero_of_degree_lt B σ τ u hu α β (by rw [mul_comm] at hβ; omega)) n
      refine ⟨b * w * c, ?_⟩
      rw [hc]
      rw [hdec] at hb
      have hw' := congrArg (algebraMap B Q) hw
      simp only [map_mul, map_pow, map_natCast, map_one, Nat.cast_mul, Nat.cast_pow] at hb hw' ⊢
      linear_combination ((p : Q) ^ m * algebraMap B Q w * algebraMap B Q c) * hb
        - (coeff α f * (p : Q) ^ (v + m) * algebraMap B Q c) * hw'
  choose bb hbb using key
  refine ⟨∑ α ∈ hfin.toFinset, bb α, ?_⟩
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ => hbb α
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.tail_subst_pAdically_small_of_integral_differential : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B) (f : MvPowerSeries τ Q), (∀ j, constantCoeff (u j) = 0) → DIn (⊤ : Ideal B) f → ∀ m : ℕ, ∃ M0 : ℕ, ∀ M ≥ M0, ∀ n : σ →₀ ℕ, ∃ b : B, MvPolynomial.eval (fun i => algebraMap B Q (z i)) (trunc' Q n (subst (up Q u) (f - (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => M) f : MvPowerSeries τ Q)))) = algebraMap B Q (p ^ m * b) := by
  first | exact @GlobalTheory.tail_subst_small | exact GlobalTheory.tail_subst_small | (intros; apply GlobalTheory.tail_subst_small <;> assumption)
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma dIn_univ_map_of_compatible {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
    {σ : Type} (φ : B →+* B) (s : Q →+* Q) (hs : ∀ b, s (algebraMap B Q b) = algebraMap B Q (φ b))
    {f : MvPowerSeries σ Q} (h : _root_.GlobalTheory.QLog.DIn (⊤ : Ideal B) f) :
    _root_.GlobalTheory.QLog.DIn (⊤ : Ideal B) (map s f) := by
  unfold _root_.GlobalTheory.QLog.DIn at h ⊢
  intro α i
  obtain ⟨b, -, hb⟩ := h α i
  refine ⟨φ b, Submodule.mem_top, ?_⟩
  rw [coeff_map, ← hs, ← hb, map_mul, map_natCast]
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
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma coeff_single_inr_of_isLift {B O : Type} [CommRing B] [CommRing O] {θ : B →+* O} {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : _root_.GlobalTheory.QLog.IsLift θ μ) (i j : Fin d) :
    coeff (Finsupp.single (Sum.inr i) 1) (μ j) = if i = j then 1 else 0 := by
  have h0 := (_root_.GlobalTheory.coeff_subst_restrict_sum (μ j)).2 (Finsupp.single i 1)
  rw [Finsupp.mapDomain_single] at h0
  rw [← h0, ← hμ.comm j]
  unfold _root_.GlobalTheory.Katz.swap _root_.GlobalTheory.Katz.at2
  have ha : HasSubst (Sum.elim (fun k : Fin d => (X (Sum.inr k) : MvPowerSeries (Fin d ⊕ Fin d) B))
      fun k : Fin d => X (Sum.inl k)) :=
    hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp)
  have hb : HasSubst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) B))
      fun k : Fin d => X k) :=
    hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp)
  rw [subst_comp_subst_apply ha hb]
  have hc : (fun s => subst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) B))
      fun k : Fin d => X k)
      (Sum.elim (fun k : Fin d => (X (Sum.inr k) : MvPowerSeries (Fin d ⊕ Fin d) B))
        (fun k : Fin d => X (Sum.inl k)) s)) =
      Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) B)) fun _ : Fin d => 0 := by
    funext s
    cases s <;> simp [subst_X hb]
  rw [hc]
  have hadd := congrFun hμ.unit j
  unfold _root_.GlobalTheory.Katz.op _root_.GlobalTheory.Katz.at2 at hadd
  rw [hadd, coeff_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Finsupp.single_left_inj]
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma subst_inr_zero_map_eq_X_of_isLift {B O Q : Type} [CommRing B] [CommRing O] [CommRing Q] [Algebra B Q] {θ : B →+* O} {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : _root_.GlobalTheory.QLog.IsLift θ μ) (j : Fin d) :
    subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q)) fun _ : Fin d => 0)
      (map (algebraMap B Q) (μ j)) = X j := by
  have hadd := congrFun hμ.unit j
  unfold _root_.GlobalTheory.Katz.op _root_.GlobalTheory.Katz.at2 at hadd
  ext α
  rw [(_root_.GlobalTheory.coeff_subst_restrict_sum _).1 α, coeff_map,
    ← (_root_.GlobalTheory.coeff_subst_restrict_sum (μ j)).1 α, hadd, coeff_X, coeff_X]
  split_ifs <;> simp
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma subst_zero_fin_eq_C_constantCoeff {Q : Type} [CommRing Q] {d : ℕ} (g : MvPowerSeries (Fin d) Q) :
    subst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) Q)) g = C (constantCoeff g) := by
  have hz : HasSubst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) Q)) :=
    hasSubst_of_constantCoeff_zero (fun _ => by simp)
  ext e
  rw [coeff_subst hz, finsum_eq_single _ 0]
  · simp only [coeff_C]
    simp [coeff_one]
  · intro n hn
    obtain ⟨s, hs⟩ : ∃ s, n s ≠ 0 := by
      by_contra h
      push_neg at h
      exact hn (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := s) (by simpa using hs) (by simp [hs])]
    simp
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma subst_inr_zero_pderiv_coboundary_eq {Q : Type} [CommRing Q] {d : ℕ} (ν : Fin d → MvPowerSeries (Fin d ⊕ Fin d) Q)
    (hν0 : ∀ j, constantCoeff (ν j) = 0)
    (hν1 : ∀ j, subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q)) fun _ : Fin d => 0)
      (ν j) = X j) (f : MvPowerSeries (Fin d) Q) (i : Fin d) :
    subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q)) fun _ : Fin d => 0)
      (pderiv Q (Sum.inr i) (subst ν f - subst (fun k => X (Sum.inl k)) f -
        subst (fun k => X (Sum.inr k)) f)) =
      ∑ j, pderiv Q j f * subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q))
        fun _ : Fin d => 0) (pderiv Q (Sum.inr i) (ν j)) - C (constantCoeff (pderiv Q i f)) := by
  have he0 : HasSubst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q))
      fun _ : Fin d => 0) := hasSubst_of_constantCoeff_zero (by rintro (k | k) <;> simp)
  have hν : HasSubst ν := hasSubst_of_constantCoeff_zero hν0
  have hL : HasSubst (fun k : Fin d => (X (Sum.inl k) : MvPowerSeries (Fin d ⊕ Fin d) Q)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hR : HasSubst (fun k : Fin d => (X (Sum.inr k) : MvPowerSeries (Fin d ⊕ Fin d) Q)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [map_sub, map_sub, _root_.GlobalTheory.PSChain.pderiv_subst_chain _ hν0, _root_.GlobalTheory.PSChain.pderiv_subst_chain _ (by simp),
    _root_.GlobalTheory.PSChain.pderiv_subst_chain _ (by simp)]
  simp only [pderiv_X, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero,
    Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← coe_substAlgHom he0]
  simp only [map_sub, map_sum, map_mul]
  rw [coe_substAlgHom he0, subst_comp_subst_apply hR he0]
  simp only [subst_comp_subst_apply hν he0, hν1, subst_X he0, Sum.elim_inr]
  rw [subst_zero_fin_eq_C_constantCoeff]
  simp only [show (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q)) = X from rfl, subst_self, id]
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma dIn_univ_of_QL_of_isLift {B O Q : Type} [CommRing B] [CommRing O]
    [CommRing Q] [Algebra B Q] {θ : B →+* O} {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : _root_.GlobalTheory.QLog.IsLift θ μ)
    {f : MvPowerSeries (Fin d) Q} (hf : _root_.GlobalTheory.QLog.QL μ ⊤ f) :
    _root_.GlobalTheory.QLog.DIn (⊤ : Ideal B) f := by
  obtain ⟨-, hlin, hcob⟩ := hf
  unfold _root_.GlobalTheory.Katz.cob1 _root_.GlobalTheory.QLog.up _root_.GlobalTheory.Katz.inL
    _root_.GlobalTheory.Katz.inR at hcob
  unfold _root_.GlobalTheory.Katz.lin at hlin
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) B) := fun j i =>
    subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) B)) fun _ : Fin d => 0)
      (pderiv B (Sum.inr i) (μ j)) with hMdef
  have hM : ∀ j i, constantCoeff (M j i) = if j = i then 1 else 0 := by
    intro j i
    rw [← coeff_zero_eq_constantCoeff_apply, hMdef, (_root_.GlobalTheory.coeff_subst_restrict_sum _).1 0,
      Finsupp.mapDomain_zero, coeff_pderiv, zero_add, coeff_single_inr_of_isLift hμ i j]
    simp [eq_comm]
  have hmap : ∀ j i, map (algebraMap B Q) (M j i) =
      subst (Sum.elim (fun k : Fin d => (X k : MvPowerSeries (Fin d) Q)) fun _ : Fin d => 0)
        (pderiv Q (Sum.inr i) (map (algebraMap B Q) (μ j))) := by
    intro j i
    ext α
    rw [coeff_map, hMdef, (_root_.GlobalTheory.coeff_subst_restrict_sum _).1 α,
      (_root_.GlobalTheory.coeff_subst_restrict_sum _).1 α, coeff_pderiv, coeff_pderiv, coeff_map]
    simp
  have hν1 := fun j => subst_inr_zero_map_eq_X_of_isLift (Q := Q) hμ j
  have hsol := _root_.GlobalTheory.InvSolve.solve (Q := Q) ⊤ M hM
    (fun j => pderiv Q j f) (fun i => ∑ j, pderiv Q j f * map (algebraMap B Q) (M j i))
    (fun i => rfl) ?_
  · intro α i
    by_cases hα : α i = 0
    · exact ⟨0, Submodule.zero_mem _, by simp [hα]⟩
    · obtain ⟨b, -, hb⟩ := hsol i (α - Finsupp.single i 1)
      refine ⟨b, Submodule.mem_top, ?_⟩
      rw [← hb, coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr hα))]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      rw [mul_comm]
      congr 1
      push_cast [Nat.one_le_iff_ne_zero.mpr hα]
      ring
  · intro i α
    simp only [hmap]
    have key := subst_inr_zero_pderiv_coboundary_eq (fun j => map (algebraMap B Q) (μ j))
      (fun j => by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hμ.const j, map_zero])
      hν1 f i
    rw [eq_sub_iff_add_eq] at key
    rw [← key, map_add, (_root_.GlobalTheory.coeff_subst_restrict_sum _).1 α, coeff_pderiv, coeff_C]
    obtain ⟨b, -, hb⟩ := hcob (Finsupp.mapDomain Sum.inl α + Finsupp.single (Sum.inr i) 1)
    obtain ⟨c, -, hc⟩ := hlin i
    refine ⟨b * ((Finsupp.mapDomain Sum.inl α (Sum.inr i) : ℕ) + 1) +
      (if α = 0 then c else 0), Submodule.mem_top, ?_⟩
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, hb]
    split_ifs <;> simp [hc]
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma exists_pow_dvd_of_theta_pow_eq_mul {p : ℕ} {B O Q : Type} [CommRing B] [CommRing Q]
    [CommRing O] [Algebra B Q] {θ : B →+* O} (hF : _root_.GlobalTheory.QLog.IsFrame p Q θ)
    (z : B) (N : ℕ) (a : O) (h : θ z ^ N = (p : O) * a) : ∃ M, (p : B) ∣ z ^ M := by
  obtain ⟨b, rfl⟩ := hF.surj a
  have hk : θ (z ^ N - (p : B) * b) = 0 := by
    rw [map_sub, map_pow, map_mul, map_natCast, h, sub_self]
  obtain ⟨w, -, hw⟩ := hF.pd _ hk
  refine ⟨N * p, ?_⟩
  have h1 : (p : B) ∣ (z ^ N) ^ p - (z ^ N - (p : B) * b) ^ p := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ p)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  have h2 : z ^ (N * p) = ((z ^ N) ^ p - (z ^ N - (p : B) * b) ^ p) + (p : B) * w := by
    rw [← hw, pow_mul]; ring
  rw [h2]
  exact dvd_add h1 (dvd_mul_right _ _)
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
private lemma hasVal_map_of_compatible {p : ℕ} {B Q : Type} [CommRing B]
    [CommRing Q] [Algebra B Q] {σ : Type} [Fintype σ] [DecidableEq σ] (φ : B →+* B)
    (s : Q →+* Q) (hs : ∀ b, s (algebraMap B Q b) = algebraMap B Q (φ b)) {z : σ → B}
    {f : MvPowerSeries σ Q} {q : Q} (h : _root_.GlobalTheory.QLog.HasVal p z f q) :
    _root_.GlobalTheory.QLog.HasVal p (fun i => φ (z i)) (map s f) (s q) := by
  unfold _root_.GlobalTheory.QLog.HasVal at h ⊢
  intro m
  obtain ⟨N, hN⟩ := h m
  refine ⟨N, fun N' hN' => ?_⟩
  obtain ⟨b, hb⟩ := hN N' hN'
  refine ⟨φ b, ?_⟩
  have key : MvPolynomial.eval (fun i => algebraMap B Q (φ (z i)))
      (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => N') (map s f)) =
      s (MvPolynomial.eval (fun i => algebraMap B Q (z i))
        (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => N') f)) := by
    rw [trunc'_map, MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    congr 1
    funext i
    simp [hs]
  rw [key, ← map_sub, hb, hs, map_mul, map_pow, map_natCast]
end GlobalTheory.QLog
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
set_option autoImplicit false
theorem _root_.GlobalTheory.QLog.hasPeriod_frob : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C]
    [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : _root_.GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε), ∀ F : _root_.GlobalTheory.QLog.BFrame ε,
    ∀ (G : _root_.GlobalTheory.PDivGroup p O) (d : ℕ) (c : _root_.GlobalTheory.QLog.Chart G d)
    (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B),
    _root_.GlobalTheory.QLog.IsLift F.θ μ' →
    (∀ i, map F.θ (μ' i) = c.μ i) →
    ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate) (y : F.B),
    _root_.GlobalTheory.QLog.QL μ' ⊤ f → c.HasPeriod F.θ t f y →
    c.HasPeriod F.θ t
      (_root_.GlobalTheory.QLog.frob p F.s f) (F.σ y) := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ ε hε F G d c μ' hlift hμ f t y hQL hper
  have hF := F.frame
  haveI := hF.complete
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := F.s_alg
  have hdiff : _root_.GlobalTheory.QLog.DIn (⊤ : Ideal F.B) f := dIn_univ_of_QL_of_isLift hlift hQL
  have hdiffs := dIn_univ_map_of_compatible _ _ hs hdiff
  rw [_root_.GlobalTheory.QLog.Chart.hasPeriod_iff c hF] at hper ⊢
  intro n z hz
  obtain ⟨q, hq, b, hb⟩ := hper n z hz
  have hznil : ∀ i, ∃ N, (p : F.B) ∣ z i ^ N := by
    intro i
    obtain ⟨N, a, ha⟩ := c.nil n i
    refine exists_pow_dvd_of_theta_pow_eq_mul hF (z i) N ((t.pt n) a) ?_
    rw [hz i, ← map_pow, ha, map_mul, map_natCast]
  have hzpnil : ∀ i, ∃ N, (p : F.B) ∣ (z i ^ p) ^ N := by
    intro i
    obtain ⟨N, hN⟩ := hznil i
    exact ⟨N, by rw [← pow_mul, mul_comm, pow_mul]; exact dvd_pow hN hp0⟩
  have hσnil : ∀ i, ∃ N, (p : F.B) ∣ F.σ (z i) ^ N := by
    intro i
    obtain ⟨N, a, ha⟩ := hznil i
    exact ⟨N, ⟨F.σ a, by rw [← map_pow, ha, map_mul, map_natCast]⟩⟩
  have h1 := hasVal_map_of_compatible (p := p) _ _ hs hq
  obtain ⟨q', hq', -⟩ := _root_.GlobalTheory.QLog.existsUnique_hasVal_of_dIn p _ _ _ F.θ
    hF (Fin d) (fun i => z i ^ p) hzpnil _ hdiffs
  have hPD : ∀ x ∈ Ideal.span {(p : F.B)}, ∃ w ∈ Ideal.span {(p : F.B)},
      x ^ p = (p : F.B) * w := by
    intro x hx
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨(p : F.B) ^ (p - 1) * e ^ p, ?_, ?_⟩
    · refine Ideal.mem_span_singleton.mpr (Dvd.dvd.mul_right (dvd_pow_self _ ?_) _)
      have := (Fact.out : p.Prime).two_le
      omega
    · rw [mul_pow, ← mul_assoc, ← pow_succ']
      congr 2
      have := (Fact.out : p.Prime).one_le
      omega
  have hcong : ∀ i, F.σ (z i) - z i ^ p ∈ Ideal.span {(p : F.B)} :=
    fun i => Ideal.mem_span_singleton.mpr (F.σ_pow (z i))
  obtain ⟨e, -, e', hee⟩ := _root_.GlobalTheory.HasValCong.hasVal_sub_mem p _ _ _ F.θ hF
    (Fin d) (fun i => F.σ (z i)) hσnil _ hPD (fun i => z i ^ p) _ _ _ hcong hdiffs
    h1 hq' 0
  obtain ⟨⟨E, hE, -⟩, -⟩ := _root_.GlobalTheory.CEval.continuous_eval p F.B
    F.B (Fin d) z hznil
  have hEX : (fun j => E ((X j : MvPowerSeries (Fin d) F.B) ^ p)) =
      fun j => z j ^ p := by
    funext j
    rw [map_pow, hE.1 j]
  have hfrob := _root_.GlobalTheory.QLog.hasVal_subst p _ _ _ F.θ hF (Fin d) z
    hznil E hE (Fin d) (fun j => (X j : MvPowerSeries (Fin d) F.B) ^ p) _ q'
    (fun j => by simp [hp0]) hdiffs (by rw [hEX]; exact hq')
  have hu : _root_.GlobalTheory.QLog.up F.Q
      (fun j => (X j : MvPowerSeries (Fin d) F.B) ^ p) = fun j => X j ^ p := by
    funext j
    simp [_root_.GlobalTheory.QLog.up]
  rw [hu] at hfrob
  refine ⟨q', by unfold _root_.GlobalTheory.QLog.frob; exact hfrob,
    F.σ b - (e + e'), ?_⟩
  have hs' := congrArg F.s hb
  simp only [map_mul, map_pow, map_natCast, hs, map_add] at hs'
  simp only [pow_zero, one_mul, map_add] at hee
  simp only [map_add, map_mul, map_sub, map_pow, map_natCast]
  linear_combination hs' - (p : F.Q) ^ n * hee
end GlobalTheory.QLog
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
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate) (y : F.B), QL μ' ⊤ f → c.HasPeriod F.θ t f y → c.HasPeriod F.θ t (frob p F.s f) (F.σ y) := by
  first | exact @GlobalTheory.QLog.hasPeriod_frob | exact GlobalTheory.QLog.hasPeriod_frob | (intros; apply GlobalTheory.QLog.hasPeriod_frob <;> assumption)
