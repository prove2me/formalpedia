-- Prove2me | solution 1 for CityBGW.product_ambiguous
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:22:34.743176+00:00
-- url     : https://prove2.me/submissions/d36aaaa3-24f6-4751-bf5d-5ef1ece8f72f

import Definitions.hex_92.hex_de.Def_CityBGW


namespace CityBGW
open Finset Polynomial

set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `s + ∑ c_j X^{j+1}`. -/
noncomputable def polyP {m : ℕ} (s : F) (c : Fin m → F) : F[X] :=
  C s + ∑ j : Fin m, C (c j) * X ^ (j.val + 1)

lemma polyP_eval {m : ℕ} (s : F) (c : Fin m → F) (x : F) :
    (polyP s c).eval x = poly s c x := by
  simp [polyP, poly, eval_finsetSum]

lemma polyP_degree_lt {m : ℕ} (s : F) (c : Fin m → F) : (polyP s c).degree < (m + 1 : ℕ) := by
  unfold polyP
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos m)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : j.val + 1 < m + 1)

lemma basis_eval_zero {n : ℕ} (α : Fin n → F) (i : Fin n) :
    (Lagrange.basis univ α i).eval 0 = lam α i := by
  rw [Lagrange.basis, eval_prod, lam]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, ← neg_sub (α k) (α i), inv_neg]; ring

lemma recon_eval {n : ℕ} (α : Fin n → F) (hα : Function.Injective α) (P : F[X])
    (hP : P.degree < n) : ∑ i, lam α i * P.eval (α i) = P.eval 0 := by
  have h := Lagrange.eq_interpolate (s := univ) (v := α) (hα.injOn) (by simpa using hP)
  conv_rhs => rw [h]
  simp [Lagrange.interpolate_apply, eval_finsetSum, basis_eval_zero, mul_comm]

theorem recombine' {n m : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hm : m < n)
    (s : F) (c : Fin m → F) :
    recon α (share α s c) = s := by
  have h := recon_eval α hα (polyP s c)
    (lt_of_lt_of_le (polyP_degree_lt s c) (by exact_mod_cast hm))
  simp only [polyP_eval] at h
  rw [recon]; simp only [share]; rw [h, ← polyP_eval]
  simp [polyP, eval_finsetSum]

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma recon_prod {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hn : 2 * t + 1 ≤ n)
    (sa sb : F) (ca cb : Fin t → F) :
    ∑ i, lam α i * (share α sa ca i * share α sb cb i) = sa * sb := by
  have hdeg : (polyP sa ca * polyP sb cb).degree < n := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have h1 := polyP_degree_lt sa ca
    have h2 := polyP_degree_lt sb cb
    have h1' : (polyP sa ca).degree ≤ (t : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one] at h1; exact Order.le_of_lt_succ h1
    have h2' : (polyP sb cb).degree ≤ (t : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one] at h2; exact Order.le_of_lt_succ h2
    calc (polyP sa ca).degree + (polyP sb cb).degree ≤ (t : WithBot ℕ) + t := add_le_add h1' h2'
      _ < n := by exact_mod_cast (by omega : t + t < n)
  have h := recon_eval α hα _ hdeg
  simp only [eval_mul, polyP_eval] at h
  simp only [share]
  rw [h]; simp [poly]

theorem mult_correct' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 2 * t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (r : Coins n t F) :
    ∃ e : Fin t → F, mulOut α (share α sa ca) (share α sb cb) r = share α (sa * sb) e := by
  refine ⟨fun j => ∑ i, lam α i * r i j, ?_⟩
  funext k
  have := recon_prod α hα hn sa sb ca cb
  simp only [mulOut, subshare, share, poly] at this ⊢
  rw [Finset.sum_congr rfl (fun x _ => mul_add (lam α x) _ _), Finset.sum_add_distrib, this]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_; ring

end CityBGW


namespace CityBGW
open Finset
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma share_sub {n m : ℕ} (α : Fin n → F) (s s' : F) (c c' : Fin m → F) (i : Fin n) :
    share α s c i - share α s' c' i = share α (s - s') (c - c') i := by
  simp only [share, poly, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

theorem beaver_correct' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (τ : Triple t F) :
    ∃ e : Fin t → F, beaverOut α (share α sa ca) (share α sb cb) τ = share α (sa * sb) e := by
  obtain ⟨x, y, cx, cy, cz⟩ := τ
  have hδ : recon α (opened α (share α sa ca) (share α sb cb) (x, y, cx, cy, cz)).1 = sa - x := by
    simp only [opened, tripleShares]
    simp only [share_sub]
    exact recombine' α hα (by omega) _ _
  have hε : recon α (opened α (share α sa ca) (share α sb cb) (x, y, cx, cy, cz)).2 = sb - y := by
    simp only [opened, tripleShares]
    simp only [share_sub]
    exact recombine' α hα (by omega) _ _
  refine ⟨fun j => cz j + (sb - y) * cx j + (sa - x) * cy j, ?_⟩
  funext i
  simp only [beaverOut, hδ, hε]
  simp only [tripleShares, share, poly, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have : ∀ j : Fin t, (sb - y) * (cx j * α i ^ (j.val + 1)) = (sb - y) * cx j * α i ^ (j.val + 1) :=
    fun j => by ring
  have h2 : ∀ j : Fin t, (sa - x) * (cy j * α i ^ (j.val + 1)) = (sa - x) * cy j * α i ^ (j.val + 1) :=
    fun j => by ring
  simp only [this, h2]
  ring

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma poly_coeffs_eval {t : ℕ} (P : F[X]) (hP : P.natDegree ≤ t) (x : F) :
    poly (P.coeff 0) (fun j : Fin t => P.coeff (j.val + 1)) x = P.eval x := by
  rw [eval_eq_sum_range' (n := t + 1) (by omega), Finset.sum_range_succ', poly]
  rw [Finset.sum_range (fun i => P.coeff (i + 1) * x ^ (i + 1))]
  simp [add_comm]

theorem product_ambiguous' {n t : ℕ} (α : Fin n → F)
    (h0 : ∀ i, α i ≠ 0) (hn : n ≤ 2 * t) :
    ∃ (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F),
      sa * sb ≠ sa' * sb' ∧
      ∀ i, share α sa ca i * share α sb cb i = share α sa' ca' i * share α sb' cb' i := by
  set A : Finset (Fin n) := univ.filter fun i => i.val < t
  set U : F[X] := ∏ i ∈ A, (X - C (α i))
  set V : F[X] := ∏ i ∈ Aᶜ, (X - C (α i))
  have hU : U.natDegree ≤ t := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    calc A.card ≤ (Finset.range t).card := by
          apply Finset.card_le_card_of_injOn (fun i => i.val)
          · intro i hi; simpa [A] using hi
          · intro i _ j _ h; exact Fin.ext h
      _ = t := Finset.card_range t
  have hV : V.natDegree ≤ t := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    calc Aᶜ.card ≤ (Finset.Ico t n).card := by
          apply Finset.card_le_card_of_injOn (fun i => i.val)
          · intro i hi; simp [A] at hi; simp [Finset.mem_Ico]; omega
          · intro i _ j _ h; exact Fin.ext h
      _ ≤ t := by simp; omega
  have hUV : ∀ i, U.eval (α i) * V.eval (α i) = 0 := by
    intro i
    by_cases hi : i ∈ A
    · rw [show U.eval (α i) = 0 from by
        rw [eval_prod]; exact Finset.prod_eq_zero hi (by simp)]; simp
    · rw [show V.eval (α i) = 0 from by
        rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_compl.2 hi) (by simp)]; simp
  have hne : U.eval 0 * V.eval 0 ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;>
    · rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using h0 i
  refine ⟨U.coeff 0, V.coeff 0, U.coeff 0, 0, fun j => U.coeff (j.val + 1),
    fun j => V.coeff (j.val + 1), fun j => U.coeff (j.val + 1), 0, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]; simpa using hne
  · intro i
    simp only [share]
    rw [poly_coeffs_eval U hU, poly_coeffs_eval V hV, hUV]
    simp [poly]

end CityBGW

open CityBGW in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F)
    (h0 : ∀ i, α i ≠ 0) (hn : n ≤ 2 * t) :
    ∃ (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F),
      sa * sb ≠ sa' * sb' ∧
      ∀ i, share α sa ca i * share α sb cb i = share α sa' ca' i * share α sb' cb' i := by
  apply product_ambiguous' <;> assumption
