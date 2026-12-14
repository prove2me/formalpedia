-- Prove2me | solution 1 for CubicProductLB.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:45:25.171715+00:00
-- url     : https://prove2.me/submissions/a4ba5364-0696-4c79-9753-c12a87f41b52

import Mathlib
import Definitions.hex_19.hex_b1.Def_CubicProductLB_signCube
import Definitions.hex_f2.hex_e4.Def_CubicProductLB_ListedFactor
import Definitions.hex_78.hex_d5.Def_CubicProductLB_HasMultilinearDegLE
import Definitions.hex_2c.hex_34.Def_CubicProductLB_AffineForm
import Definitions.hex_a2.hex_09.Def_CubicProductLB_IsJunta

open CubicProductLB

namespace P2M_93222123

open MvPolynomial Finset

/-- off-diagonal coefficient matrix -/
noncomputable def offD {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) : Fin n → Fin n → ZMod 3 :=
  fun i j => if i = j then 0 else Q.coeff (Finsupp.single i 1 + Finsupp.single j 1)

lemma exp_cases {n : ℕ} (m : Fin n →₀ ℕ) (hm : (m.sum fun _ e => e) ≤ 2) :
    m = 0 ∨ (∃ a, m = Finsupp.single a 1) ∨
      (∃ a b, m = Finsupp.single a 1 + Finsupp.single b 1) := by
  classical
  have hc : Multiset.card (Finsupp.toMultiset m) ≤ 2 := by
    rw [Finsupp.card_toMultiset]; exact hm
  have key : Multiset.toFinsupp (Finsupp.toMultiset m) = m := Finsupp.toMultiset_toFinsupp m
  obtain h | h | h : Multiset.card (Finsupp.toMultiset m) = 0 ∨
      Multiset.card (Finsupp.toMultiset m) = 1 ∨ Multiset.card (Finsupp.toMultiset m) = 2 := by
    omega
  · left
    rw [Multiset.card_eq_zero] at h
    rw [← key, h, Multiset.toFinsupp_zero]
  · right; left
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
    exact ⟨a, by rw [← key, ha, Multiset.toFinsupp_singleton]⟩
  · right; right
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h
    refine ⟨a, b, ?_⟩
    rw [← key, hab, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]

/-- the formal expansion of a monomial of degree ≤ 2 on the sign cube -/
noncomputable def R {n : ℕ} (m : Fin n →₀ ℕ) (x : Fin n → ZMod 3) : ZMod 3 :=
  (if m = 0 then 1 else 0) + ∑ i, (if m = Finsupp.single i 2 then 1 else 0) +
    ∑ i, (if m = Finsupp.single i 1 then x i else 0) +
    2 * ∑ i, ∑ j, (if i = j then 0 else
      if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)

lemma sq_cube {n : ℕ} {x : Fin n → ZMod 3} (hx : x ∈ signCube n) (i : Fin n) :
    x i * x i = 1 := by
  rcases hx i with h | h <;> rw [h] <;> decide

lemma deg_ne {n : ℕ} {f g : Fin n →₀ ℕ} (h : Finsupp.degree f ≠ Finsupp.degree g) : f ≠ g :=
  fun e => h (by rw [e])

lemma pair_eq_iff {n : ℕ} {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) =
        Finsupp.single i 1 + Finsupp.single j 1 ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    have hi := DFunLike.congr_fun h i
    have hj := DFunLike.congr_fun h j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi hj
    split_ifs at hi hj <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

lemma prod_single_pow {n : ℕ} (x : Fin n → ZMod 3) (a : Fin n) (k : ℕ) :
    (∏ i, x i ^ (Finsupp.single a k : Fin n →₀ ℕ) i) = x a ^ k := by
  classical
  simp [Finsupp.single_apply, pow_ite]

lemma monomial_eval_cube {n : ℕ} {x : Fin n → ZMod 3} (hx : x ∈ signCube n) (m : Fin n →₀ ℕ)
    (hm : (m.sum fun _ e => e) ≤ 2) :
    (∏ i, x i ^ m i) = R m x := by
  classical
  have d0 : ∀ i (k : ℕ), k ≠ 0 → (0 : Fin n →₀ ℕ) ≠ Finsupp.single i k := fun i k hk =>
    deg_ne (by simp [Finsupp.degree_single]; omega)
  have d01 : ∀ i j : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
    fun i j => deg_ne (by simp [map_add, Finsupp.degree_single])
  have d12 : ∀ a i : Fin n, Finsupp.single a 1 ≠ Finsupp.single i 2 :=
    fun a i => deg_ne (by simp [Finsupp.degree_single])
  have d1s : ∀ a i j : Fin n, Finsupp.single a 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
    fun a i j => deg_ne (by simp [map_add, Finsupp.degree_single])
  have d11 : ∀ a i : Fin n, Finsupp.single a 1 = Finsupp.single i 1 ↔ a = i :=
    fun a i => Finsupp.single_left_inj one_ne_zero
  rcases exp_cases m hm with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simp only [R, Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one, if_true]
    simp [d0 _ 2 (by norm_num), d0 _ 1 one_ne_zero, d01]
  · simp only [R]
    have h1 : (∏ i, x i ^ (Finsupp.single a 1 : Fin n →₀ ℕ) i) = x a := by
      simp [Finsupp.single_apply, pow_ite]
    rw [h1]
    simp [d12, d1s, d11, (d0 a 1 one_ne_zero).symm]
  · have h3 : (3 : ZMod 3) = 0 := by decide
    by_cases hab : a = b
    · subst hab
      have e2 : (Finsupp.single a 1 + Finsupp.single a 1 : Fin n →₀ ℕ) = Finsupp.single a 2 := by
        rw [← Finsupp.single_add]
      rw [e2, prod_single_pow]
      have hoff : ∀ i j : Fin n, i ≠ j → Finsupp.single a 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
        intro i j hij h
        have := DFunLike.congr_fun h a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply] at this
        split_ifs at this <;> omega
      have h21 : ∀ i : Fin n, Finsupp.single a 2 ≠ Finsupp.single i 1 := fun i h => d12 i a h.symm
      have h22 : ∀ i : Fin n, Finsupp.single a 2 = Finsupp.single i 2 ↔ a = i :=
        fun i => Finsupp.single_left_inj (by norm_num)
      simp only [R]
      have hz : ∀ i j : Fin n, (if i = j then (0 : ZMod 3) else
          if Finsupp.single a 2 = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0) = 0 := by
        intro i j
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, hoff i j hij]
      simp only [hz, sum_const_zero, mul_zero, add_zero]
      simp [h22, (d0 a 2 (by norm_num)).symm, h21, sq, sq_cube hx a]
    · have hprod : (∏ i, x i ^ ((Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) i)) =
          x a * x b := by
        simp only [Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib, prod_single_pow, pow_one]
      rw [hprod]
      have h2 : ∀ i : Fin n, Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 2 := by
        intro i h
        have := DFunLike.congr_fun h a
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at this
        split_ifs at this <;> simp_all
      have hpt : ∀ i j : Fin n, (if i = j then (0 : ZMod 3) else
          if Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1
          then x i * x j else 0) =
          (if i = a then (if j = b then x a * x b else 0) else 0) +
          (if i = b then (if j = a then x b * x a else 0) else 0) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          by_cases hia : i = a
          · subst hia; simp [hab]
          · simp [hia]
        · simp only [if_neg hij, pair_eq_iff hab hij]
          by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hib : i = b <;>
            by_cases hja : j = a <;> simp_all
      simp only [R]
      simp only [hpt, sum_add_distrib]
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, (if i = a then (if j = b then x a * x b else 0) else 0))
          = x a * x b := by simp
      have hs2 : (∑ i : Fin n, ∑ j : Fin n, (if i = b then (if j = a then x b * x a else 0) else 0))
          = x b * x a := by simp
      rw [hs1, hs2]
      have e0 : (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) ≠ 0 := (d01 a b).symm
      have e1 : ∀ i : Fin n, Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 1 :=
        fun i h => d1s i a b h.symm
      simp only [e0, h2, e1, if_false, sum_const_zero, zero_add]
      linear_combination (-(x a * x b)) * h3

lemma sum_supp_ite {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (m₀ : Fin n →₀ ℕ) (v : ZMod 3) :
    ∑ m ∈ Q.support, Q.coeff m * (if m = m₀ then v else 0) = Q.coeff m₀ * v := by
  classical
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

lemma eval_cube {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (hQ : Q.totalDegree ≤ 2)
    {x : Fin n → ZMod 3} (hx : x ∈ signCube n) :
    eval x Q = (Q.coeff 0 + ∑ i, Q.coeff (Finsupp.single i 2)) +
      ∑ i, Q.coeff (Finsupp.single i 1) * x i +
      2 * ∑ i, ∑ j, offD Q i j * x i * x j := by
  classical
  rw [eval_eq']
  have h1 : ∀ m ∈ Q.support, Q.coeff m * ∏ i, x i ^ m i = Q.coeff m * R m x := by
    intro m hm
    rw [monomial_eval_cube hx m ((le_totalDegree hm).trans hQ)]
  rw [Finset.sum_congr rfl h1]
  have e0 : ∑ m ∈ Q.support, Q.coeff m * (if m = 0 then 1 else 0) = Q.coeff 0 := by
    rw [sum_supp_ite, mul_one]
  have e1 : ∑ m ∈ Q.support, Q.coeff m * ∑ i, (if m = Finsupp.single i 2 then 1 else 0) =
      ∑ i, Q.coeff (Finsupp.single i 2) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [sum_supp_ite, mul_one]
  have e2 : ∑ m ∈ Q.support, Q.coeff m * ∑ i, (if m = Finsupp.single i 1 then x i else 0) =
      ∑ i, Q.coeff (Finsupp.single i 1) * x i := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [sum_supp_ite]
  have e3 : ∑ m ∈ Q.support, Q.coeff m * (2 * ∑ i, ∑ j, (if i = j then 0 else
      if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)) =
      2 * ∑ i, ∑ j, offD Q i j * x i * x j := by
    have : ∀ m ∈ Q.support, Q.coeff m * (2 * ∑ i, ∑ j, (if i = j then (0 : ZMod 3) else
        if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0)) =
        2 * ∑ i, ∑ j, Q.coeff m * (if i = j then (0 : ZMod 3) else
        if m = Finsupp.single i 1 + Finsupp.single j 1 then x i * x j else 0) := by
      intro m _
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i = j
    · simp [hij, offD]
    · simp only [if_neg hij, sum_supp_ite, offD]
      ring
  simp only [R, mul_add, Finset.sum_add_distrib]
  rw [e0, e1, e2, e3]


/-! ## Arithmetic facts in `ZMod 3` -/

lemma z3_sq_one (x : ZMod 3) (hx : x ≠ 0) : x * x = 1 := by
  revert x; decide

lemma z3_rel2 : ∀ a b c d : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a * d + c * b = 0 → a * c = -(b * d) := by
  decide

lemma z3_final : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x * x = -(y * y) → False := by
  decide

lemma z3_two_mul : ∀ x : ZMod 3, 2 * x = 0 → x = 0 := by
  decide

lemma z3_sum3 : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z = 0 → x = y := by
  decide

lemma z3_cover : ∀ K l1 l2 y : ZMod 3, l1 ≠ 0 → l2 ≠ 0 →
    (K + l1 + l2 = y ∨ K + l1 - l2 = y ∨ K - l1 + l2 = y ∨ K - l1 - l2 = y) := by
  decide

lemma z3_k : ∀ e k : ZMod 3, (e = 1 ∨ e = -1) → e + k ≠ 0 → e * 2 + k ≠ 0 → k = 0 := by
  decide

lemma z3_unit : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by
  decide

lemma z3_three_rel (a1 b1 a2 b2 a3 b3 : ZMod 3) (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) (ha2 : a2 ≠ 0)
    (hb2 : b2 ≠ 0) (ha3 : a3 ≠ 0) (hb3 : b3 ≠ 0) (h12 : a1 * b2 + a2 * b1 = 0)
    (h13 : a1 * b3 + a3 * b1 = 0) (h23 : a2 * b3 + a3 * b2 = 0) : False := by
  have e12 := z3_rel2 a1 b1 a2 b2 ha1 hb1 ha2 hb2 h12
  have e13 := z3_rel2 a1 b1 a3 b3 ha1 hb1 ha3 hb3 h13
  have e23 := z3_rel2 a2 b2 a3 b3 ha2 hb2 ha3 hb3 h23
  apply z3_final (a1 * a2 * a3) (b1 * b2 * b3) (mul_ne_zero (mul_ne_zero ha1 ha2) ha3)
    (mul_ne_zero (mul_ne_zero hb1 hb2) hb3)
  have : (a1 * a2 * a3) * (a1 * a2 * a3) = (a1 * a2) * (a1 * a3) * (a2 * a3) := by ring
  rw [this, e12, e13, e23]; ring

/-- the four-point identity behind the star condition -/
lemma S_ident (K α β : ZMod 3)
    (h : ∀ a b : ZMod 3, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (K + 4 * (a * α + b * β)) ^ 2 = 1) : α * β = 0 := by
  have e1 := h 1 1 (Or.inl rfl) (Or.inl rfl)
  have e2 := h 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have e3 := h (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have e4 := h (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have h128 : (128 : ZMod 3) * (α * β) = 0 := by linear_combination e1 - e2 - e3 + e4
  have h2 : (128 : ZMod 3) = 2 := by decide
  rw [h2] at h128
  exact z3_two_mul _ h128

/-- the sixteen-point identity behind the hafnian condition -/
lemma H_ident (K b1 b2 b3 b4 n12 n13 n14 n23 n24 n34 : ZMod 3)
    (h : ∀ a b c d : ZMod 3, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      (d = 1 ∨ d = -1) →
      (K + 4 * (a * b1 + b * b2 + c * b3 + d * b4) +
        4 * (n12 * a * b + n13 * a * c + n14 * a * d + n23 * b * c + n24 * b * d +
          n34 * c * d)) ^ 2 = 1) :
    n12 * n34 + n13 * n24 + n14 * n23 = 0 := by
  have p1 : (1 : ZMod 3) = 1 ∨ (1 : ZMod 3) = -1 := Or.inl rfl
  have m1 : (-1 : ZMod 3) = 1 ∨ (-1 : ZMod 3) = -1 := Or.inr rfl
  have e0 := h 1 1 1 1 p1 p1 p1 p1
  have e1 := h 1 1 1 (-1) p1 p1 p1 m1
  have e2 := h 1 1 (-1) 1 p1 p1 m1 p1
  have e3 := h 1 1 (-1) (-1) p1 p1 m1 m1
  have e4 := h 1 (-1) 1 1 p1 m1 p1 p1
  have e5 := h 1 (-1) 1 (-1) p1 m1 p1 m1
  have e6 := h 1 (-1) (-1) 1 p1 m1 m1 p1
  have e7 := h 1 (-1) (-1) (-1) p1 m1 m1 m1
  have e8 := h (-1) 1 1 1 m1 p1 p1 p1
  have e9 := h (-1) 1 1 (-1) m1 p1 p1 m1
  have e10 := h (-1) 1 (-1) 1 m1 p1 m1 p1
  have e11 := h (-1) 1 (-1) (-1) m1 p1 m1 m1
  have e12 := h (-1) (-1) 1 1 m1 m1 p1 p1
  have e13 := h (-1) (-1) 1 (-1) m1 m1 p1 m1
  have e14 := h (-1) (-1) (-1) 1 m1 m1 m1 p1
  have e15 := h (-1) (-1) (-1) (-1) m1 m1 m1 m1
  have h512 : (512 : ZMod 3) * (n12 * n34 + n13 * n24 + n14 * n23) = 0 := by
    linear_combination e0 - e1 - e2 + e3 - e4 + e5 + e6 - e7 - e8 + e9 + e10 - e11 + e12 - e13
      - e14 + e15
  have h2 : (512 : ZMod 3) = 2 := by decide
  rw [h2] at h512
  exact z3_two_mul _ h512

/-! ## Combinatorics of the coefficient matrix -/

section comb

variable {V : Type} [Fintype V] [DecidableEq V]

/-- the hafnian condition on four distinct indices -/
def HCond (N : V → V → ZMod 3) : Prop :=
  ∀ p q r s : V, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    N p q * N r s + N p r * N q s + N p s * N q r = 0

/-- the star condition -/
def SCond (N : V → V → ZMod 3) : Prop :=
  ∀ p q : V, p ≠ q → N p q = 0 → (∑ k, N p k) * (∑ k, N q k) = 0

variable {N : V → V → ZMod 3}

omit [Fintype V] [DecidableEq V] in
lemma lemA (hsymm : ∀ p q, N p q = N q p) (hdiag : ∀ p, N p p = 0) (hH : HCond N)
    {p q w : V} (hpq : p ≠ q) (hN : N p q = 0) (hq : ∃ z, N q z ≠ 0) (hw : N p w ≠ 0) :
    N q w ≠ 0 := by
  intro hqw
  obtain ⟨z, hz⟩ := hq
  have hwp : w ≠ p := by rintro rfl; exact hw (hdiag _)
  have hwq : w ≠ q := by rintro rfl; exact hw hN
  have hzq : z ≠ q := by rintro rfl; exact hz (hdiag _)
  have hzp : z ≠ p := by rintro rfl; exact hz (by rw [hsymm]; exact hN)
  have hzw : z ≠ w := by rintro rfl; exact hz hqw
  have h := hH p w q z (Ne.symm hwp) hpq (Ne.symm hzp) hwq (Ne.symm hzw) (Ne.symm hzq)
  rw [hN, hsymm w q, hqw] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  exact mul_ne_zero hw hz h

omit [Fintype V] [DecidableEq V] in
lemma lemC (hdiag : ∀ p, N p p = 0) (hH : HCond N)
    {p q w1 w2 w3 : V} (hpq : p ≠ q) (hN : N p q = 0)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (hp1 : N p w1 ≠ 0) (hp2 : N p w2 ≠ 0) (hp3 : N p w3 ≠ 0)
    (hq1 : N q w1 ≠ 0) (hq2 : N q w2 ≠ 0) (hq3 : N q w3 ≠ 0) : False := by
  have hne : ∀ w, N p w ≠ 0 → w ≠ p ∧ w ≠ q := fun w hw =>
    ⟨by rintro rfl; exact hw (hdiag _), by rintro rfl; exact hw hN⟩
  have rel : ∀ u v, u ≠ v → N p u ≠ 0 → N p v ≠ 0 → N p u * N q v + N p v * N q u = 0 := by
    intro u v huv hu hv
    obtain ⟨hup, huq⟩ := hne u hu
    obtain ⟨hvp, hvq⟩ := hne v hv
    have h := hH p q u v hpq (Ne.symm hup) (Ne.symm hvp) (Ne.symm huq) (Ne.symm hvq) huv
    rw [hN] at h
    linear_combination h
  exact z3_three_rel _ _ _ _ _ _ hp1 hq1 hp2 hq2 hp3 hq3 (rel _ _ h12 hp1 hp2)
    (rel _ _ h13 hp1 hp3) (rel _ _ h23 hp2 hp3)

omit [Fintype V] [DecidableEq V] in
lemma lemD (hH : HCond N) (hdiag : ∀ p, N p p = 0)
    {r1 r2 r3 w w' : V} (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) (hww : w ≠ w')
    (n12 : N r1 r2 = 0) (n13 : N r1 r3 = 0) (n23 : N r2 r3 = 0)
    (a1 : N r1 w ≠ 0) (a2 : N r2 w ≠ 0) (a3 : N r3 w ≠ 0)
    (b1 : N r1 w' ≠ 0) (b2 : N r2 w' ≠ 0) (b3 : N r3 w' ≠ 0) : False := by
  have rel : ∀ u v, u ≠ v → N u v = 0 → N u w ≠ 0 → N v w ≠ 0 → N u w' ≠ 0 → N v w' ≠ 0 →
      N u w * N v w' + N v w * N u w' = 0 := by
    intro u v huv hN huw hvw huw' hvw'
    have hwu : w ≠ u := by rintro rfl; exact huw (hdiag _)
    have hwv : w ≠ v := by rintro rfl; exact hvw (hdiag _)
    have hw'u : w' ≠ u := by rintro rfl; exact huw' (hdiag _)
    have hw'v : w' ≠ v := by rintro rfl; exact hvw' (hdiag _)
    have h := hH u v w w' huv (Ne.symm hwu) (Ne.symm hw'u) (Ne.symm hwv) (Ne.symm hw'v) hww
    rw [hN] at h
    linear_combination h
  exact z3_three_rel _ _ _ _ _ _ a1 b1 a2 b2 a3 b3 (rel _ _ h12 n12 a1 a2 b1 b2)
    (rel _ _ h13 n13 a1 a3 b1 b3) (rel _ _ h23 n23 a2 a3 b2 b3)

omit [DecidableEq V] in
lemma lemE (hS : SCond N) {p q w : V} (hpq : p ≠ q) (hN : N p q = 0)
    (hpw : N p w ≠ 0) (hqw : N q w ≠ 0) (hp : ∀ k, k ≠ w → N p k = 0)
    (hq : ∀ k, k ≠ w → N q k = 0) : False := by
  have h := hS p q hpq hN
  rw [Finset.sum_eq_single w (fun k _ hk => hp k hk) (by simp),
    Finset.sum_eq_single w (fun k _ hk => hq k hk) (by simp)] at h
  exact mul_ne_zero hpw hqw h

theorem clique (hsymm : ∀ p q, N p q = N q p) (hdiag : ∀ p, N p p = 0) (hH : HCond N)
    (hS : SCond N) (R : Finset V) (hR : ∀ p, p ∈ R ↔ ∃ q, N p q ≠ 0) (hcard : 5 ≤ R.card) :
    ∀ p ∈ R, ∀ q ∈ R, p ≠ q → N p q ≠ 0 := by
  intro p hp q hq hpq hN
  have hpR := (hR p).1 hp
  have hqR := (hR q).1 hq
  have A1 : ∀ w, N p w ≠ 0 → N q w ≠ 0 := fun w hw => lemA hsymm hdiag hH hpq hN hqR hw
  have A2 : ∀ w, N q w ≠ 0 → N p w ≠ 0 := fun w hw =>
    lemA hsymm hdiag hH (Ne.symm hpq) (by rw [hsymm]; exact hN) hpR hw
  obtain ⟨w, hw⟩ := hpR
  by_cases h1 : ∃ w', w' ≠ w ∧ N p w' ≠ 0
  · obtain ⟨w', hw'w, hw'⟩ := h1
    by_cases h2 : ∃ w'', w'' ≠ w ∧ w'' ≠ w' ∧ N p w'' ≠ 0
    · obtain ⟨w'', h1', h2', hw''⟩ := h2
      exact lemC hdiag hH hpq hN (Ne.symm hw'w) (Ne.symm h1') (Ne.symm h2') hw hw' hw''
        (A1 _ hw) (A1 _ hw') (A1 _ hw'')
    · have h2' : ∀ w'', w'' ≠ w → w'' ≠ w' → N p w'' = 0 := by
        intro w'' a b
        by_contra hc
        exact h2 ⟨w'', a, b, hc⟩
      -- every vertex of R outside {w, w'} has neighbourhood exactly {w, w'}
      have key : ∀ r ∈ R, r ≠ w → r ≠ w' →
          (∀ k, N r k ≠ 0 → k = w ∨ k = w') ∧ N r w ≠ 0 ∧ N r w' ≠ 0 := by
        intro r hr hrw hrw'
        have hpr : N p r = 0 := h2' r hrw hrw'
        by_cases hrp : r = p
        · subst hrp
          refine ⟨fun k hk => ?_, hw, hw'⟩
          by_contra hc
          exact hk (h2' k (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)))
        · have hrR := (hR r).1 hr
          refine ⟨fun k hk => ?_, lemA hsymm hdiag hH (Ne.symm hrp) hpr hrR hw,
            lemA hsymm hdiag hH (Ne.symm hrp) hpr hrR hw'⟩
          have hk' : N p k ≠ 0 :=
            lemA hsymm hdiag hH hrp (by rw [hsymm]; exact hpr) ⟨w, hw⟩ hk
          by_contra hc
          exact hk' (h2' k (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)))
      have hcard' : 2 < ((R.erase w).erase w').card := by
        have e1 := Finset.pred_card_le_card_erase (s := R) (a := w)
        have e2 := Finset.pred_card_le_card_erase (s := R.erase w) (a := w')
        omega
      obtain ⟨r1, hr1, r2, hr2, r3, hr3, h12, h13, h23⟩ := Finset.two_lt_card.1 hcard'
      simp only [Finset.mem_erase] at hr1 hr2 hr3
      obtain ⟨k1, a1, b1⟩ := key r1 hr1.2.2 hr1.2.1 hr1.1
      obtain ⟨k2, a2, b2⟩ := key r2 hr2.2.2 hr2.2.1 hr2.1
      obtain ⟨k3, a3, b3⟩ := key r3 hr3.2.2 hr3.2.1 hr3.1
      have nz : ∀ u v, (∀ k, N u k ≠ 0 → k = w ∨ k = w') → v ≠ w → v ≠ w' → N u v = 0 := by
        intro u v hu hvw hvw'
        by_contra hc
        rcases hu v hc with h | h
        · exact hvw h
        · exact hvw' h
      exact lemD hH hdiag h12 h13 h23 (Ne.symm hw'w) (nz _ _ k1 hr2.2.1 hr2.1)
        (nz _ _ k1 hr3.2.1 hr3.1) (nz _ _ k2 hr3.2.1 hr3.1) a1 a2 a3 b1 b2 b3
  · have h1' : ∀ w', w' ≠ w → N p w' = 0 := by
      intro w' a
      by_contra hc
      exact h1 ⟨w', a, hc⟩
    have hq' : ∀ k, k ≠ w → N q k = 0 := by
      intro k hk
      by_contra hc
      exact A2 k hc (h1' k hk)
    exact lemE hS hpq hN hw (A1 _ hw) h1' hq'

omit [Fintype V] in
/-- the rank-one structure of a clique -/
theorem rank_one (hsymm : ∀ p q, N p q = N q p) (hH : HCond N)
    (R : Finset V) (hR : ∀ p, p ∈ R ↔ ∃ q, N p q ≠ 0) (hcard : 3 ≤ R.card)
    (hcl : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → N p q ≠ 0) :
    ∃ (lam : ZMod 3) (l : V → ZMod 3), lam ≠ 0 ∧ ∀ p q, p ≠ q → N p q = lam * l p * l q := by
  have hout : ∀ p, p ∉ R → ∀ q, N p q = 0 := by
    intro p hp q
    by_contra hc
    exact hp ((hR p).2 ⟨q, hc⟩)
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.1 (by omega : 2 < R.card)
  obtain ⟨T, hT⟩ : ∃ T : V → V → ZMod 3, ∀ p q, T p q = N p q * N p u * N q u :=
    ⟨_, fun _ _ => rfl⟩
  have K4 : ∀ p q r, p ∈ R → q ∈ R → r ∈ R → p ≠ q → p ≠ r → q ≠ r → p ≠ u → q ≠ u →
      r ≠ u → N p q * N r u = N p r * N q u := by
    intro p q r hp hq hr hpq hpr hqr hpu hqu hru
    have h := hH p q r u hpq hpr hpu hqr hqu hru
    exact z3_sum3 _ _ _ (mul_ne_zero (hcl p hp q hq hpq) (hcl r hr u hu hru))
      (mul_ne_zero (hcl p hp r hr hpr) (hcl q hq u hu hqu))
      (mul_ne_zero (hcl p hp u hu hpu) (hcl q hq r hr hqr)) h
  have T1 : ∀ p q r, p ∈ R → q ∈ R → r ∈ R → p ≠ q → p ≠ r → q ≠ r → p ≠ u → q ≠ u →
      r ≠ u → T p q = T p r := by
    intro p q r hp hq hr hpq hpr hqr hpu hqu hru
    have hk := K4 p q r hp hq hr hpq hpr hqr hpu hqu hru
    have hru' := hcl r hr u hu hru
    have hqu' := hcl q hq u hu hqu
    have e1 := z3_sq_one _ hru'
    have e2 := z3_sq_one _ hqu'
    have : T p q * N r u = T p r * N r u := by
      rw [hT p q, hT p r]
      linear_combination (N p u * N q u) * hk + (N p r * N p u) * e2 - (N p r * N p u) * e1
    exact mul_right_cancel₀ hru' this
  have Tsymm : ∀ p q, T p q = T q p := by
    intro p q; rw [hT p q, hT q p, hsymm p q]; ring
  have Tconst : ∀ p q, p ∈ R → q ∈ R → p ≠ q → p ≠ u → q ≠ u → T p q = T v w := by
    intro p q hp hq hpq hpu hqu
    have hvu : v ≠ u := Ne.symm huv
    have hwu : w ≠ u := Ne.symm huw
    have step : ∀ a b c, a ∈ R → b ∈ R → c ∈ R → a ≠ u → b ≠ u → c ≠ u → a ≠ b → a ≠ c →
        T a b = T a c := by
      intro a b c ha hb hc hau hbu hcu hab hac
      by_cases hbc : b = c
      · rw [hbc]
      · exact T1 a b c ha hb hc hab hac hbc hau hbu hcu
    have hpv : T p q = T v (if p = v then q else p) := by
      by_cases h : p = v
      · subst h; simp
      · rw [if_neg h]
        by_cases hqv : q = v
        · subst hqv; exact Tsymm _ _
        · rw [step p q v hp hq hv hpu hqu hvu hpq h, Tsymm]
    rw [hpv]
    split_ifs with h
    · subst h
      by_cases hqw : q = w
      · rw [hqw]
      · exact step _ _ _ hp hq hw hpu hqu hwu hpq hvw
    · exact step _ _ _ hv hp hw hvu hpu hwu (Ne.symm h) hvw
  have hlam0 : T v w ≠ 0 := by
    rw [hT v w]
    exact mul_ne_zero (mul_ne_zero (hcl v hv w hw hvw)
      (hcl v hv u hu (Ne.symm huv))) (hcl w hw u hu (Ne.symm huw))
  have hlam : T v w * T v w = 1 := z3_sq_one _ hlam0
  obtain ⟨l, hlu, hlp⟩ : ∃ l : V → ZMod 3, l u = T v w ∧ ∀ p, p ≠ u → l p = N p u :=
    ⟨fun p => if p = u then T v w else N p u, by simp, fun p hp => by simp [hp]⟩
  refine ⟨T v w, l, hlam0, ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu
    have hqu : q ≠ p := Ne.symm hpq
    rw [hlu, hlp q hqu, hsymm p q]
    linear_combination (-(N q p)) * hlam
  · by_cases hqu : q = u
    · subst hqu
      rw [hlu, hlp p hpu]
      linear_combination (-(N p q)) * hlam
    · rw [hlp p hpu, hlp q hqu]
      by_cases hp : p ∈ R
      · by_cases hq : q ∈ R
        · have e := Tconst p q hp hq hpq hpu hqu
          have e1 := z3_sq_one _ (hcl p hp u hu hpu)
          have e2 := z3_sq_one _ (hcl q hq u hu hqu)
          rw [hT p q] at e
          linear_combination (N p u * N q u) * e - (N p q * N q u * N q u) * e1 - N p q * e2
        · rw [hout q hq u, hsymm, hout q hq p]; ring
      · rw [hout p hp u, hout p hp q]; ring

end comb

/-! ## Expansions of the homogenized quadratic form -/

section expand

variable {V : Type} [Fintype V] [DecidableEq V]

lemma S_split (N : V → V → ZMod 3) (hsymm : ∀ p q, N p q = N q p) (T : Finset V)
    (X : V → ZMod 3) (hX : ∀ k, k ∉ T → X k = 1) :
    (∑ p, ∑ q, N p q * X p * X q) =
    (∑ p ∈ Tᶜ, ∑ q ∈ Tᶜ, N p q) + 2 * ∑ t ∈ T, X t * (∑ k ∈ Tᶜ, N t k) +
      ∑ t ∈ T, ∑ t' ∈ T, N t t' * X t * X t' := by
  have hX' : ∀ k ∈ Tᶜ, X k = 1 := fun k hk => hX k (Finset.mem_compl.1 hk)
  have inner : ∀ p, (∑ q, N p q * X p * X q) =
      X p * ((∑ q ∈ T, N p q * X q) + ∑ q ∈ Tᶜ, N p q) := by
    intro p
    rw [← Finset.sum_add_sum_compl T, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro q _; ring
    · apply Finset.sum_congr rfl; intro q hq; rw [hX' q hq]; ring
  simp only [inner]
  rw [← Finset.sum_add_sum_compl T]
  have h1 : ∑ p ∈ T, X p * ((∑ q ∈ T, N p q * X q) + ∑ q ∈ Tᶜ, N p q) =
      ∑ t ∈ T, ∑ t' ∈ T, N t t' * X t * X t' + ∑ t ∈ T, X t * (∑ k ∈ Tᶜ, N t k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [mul_add, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro q _; ring
  have h2 : ∑ p ∈ Tᶜ, X p * ((∑ q ∈ T, N p q * X q) + ∑ q ∈ Tᶜ, N p q) =
      ∑ t ∈ T, X t * (∑ k ∈ Tᶜ, N t k) + ∑ p ∈ Tᶜ, ∑ q ∈ Tᶜ, N p q := by
    have : ∀ p ∈ Tᶜ, X p * ((∑ q ∈ T, N p q * X q) + ∑ q ∈ Tᶜ, N p q) =
        (∑ q ∈ T, N p q * X q) + ∑ q ∈ Tᶜ, N p q := by
      intro p hp; rw [hX' p hp, one_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [hsymm k t]; ring
  rw [h1, h2]; ring

lemma L_split (l : V → ZMod 3) (T : Finset V) (X : V → ZMod 3) (hX : ∀ k, k ∉ T → X k = 1) :
    ∑ k, l k * X k = ∑ t ∈ T, l t * X t + ∑ k ∈ Tᶜ, l k := by
  rw [← Finset.sum_add_sum_compl T]
  congr 1
  apply Finset.sum_congr rfl; intro k hk; rw [hX k (Finset.mem_compl.1 hk), mul_one]

lemma derive_S (N : V → V → ZMod 3) (c : ZMod 3) (hsymm : ∀ p q, N p q = N q p)
    (hdiag : ∀ p, N p p = 0)
    (hF : ∀ X : V → ZMod 3, (∀ k, X k = 1 ∨ X k = -1) →
      c + 2 * ∑ p, ∑ q, N p q * X p * X q ≠ 0) : SCond N := by
  intro p q hpq hN
  have key : ∀ a b : ZMod 3, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      ((c + 2 * ∑ k ∈ ({p, q} : Finset V)ᶜ, ∑ l ∈ ({p, q} : Finset V)ᶜ, N k l) +
        4 * (a * ∑ k ∈ ({p, q} : Finset V)ᶜ, N p k + b * ∑ k ∈ ({p, q} : Finset V)ᶜ, N q k))
        ^ 2 = 1 := by
    intro a b ha hb
    let X : V → ZMod 3 := fun k => if k = p then a else if k = q then b else 1
    have hXc : ∀ k, X k = 1 ∨ X k = -1 := by
      intro k; simp only [X]; split_ifs
      · exact ha
      · exact hb
      · left; rfl
    have hXT : ∀ k, k ∉ ({p, q} : Finset V) → X k = 1 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [X, if_neg hk.1, if_neg hk.2]
    have hXp : X p = a := by simp [X]
    have hXq : X q = b := by simp [X, Ne.symm hpq]
    have h := hF X hXc
    rw [S_split N hsymm _ X hXT, Finset.sum_pair hpq, Finset.sum_pair hpq, Finset.sum_pair hpq,
      Finset.sum_pair hpq] at h
    simp only [hXp, hXq, hdiag, hsymm q p, hN] at h
    have h' : (c + 2 * ∑ k ∈ ({p, q} : Finset V)ᶜ, ∑ l ∈ ({p, q} : Finset V)ᶜ, N k l) +
        4 * (a * ∑ k ∈ ({p, q} : Finset V)ᶜ, N p k + b * ∑ k ∈ ({p, q} : Finset V)ᶜ, N q k)
        ≠ 0 := fun h0 => h (by linear_combination h0)
    rw [pow_two]; exact z3_sq_one _ h'
  have hab := S_ident _ _ _ key
  have sp : ∑ k, N p k = ∑ k ∈ ({p, q} : Finset V)ᶜ, N p k := by
    rw [← Finset.sum_add_sum_compl ({p, q} : Finset V), Finset.sum_pair hpq, hdiag, hN]; ring
  have sq : ∑ k, N q k = ∑ k ∈ ({p, q} : Finset V)ᶜ, N q k := by
    rw [← Finset.sum_add_sum_compl ({p, q} : Finset V), Finset.sum_pair hpq, hdiag, hsymm q p,
      hN]; ring
  rw [sp, sq]; exact hab

lemma derive_H (N : V → V → ZMod 3) (c : ZMod 3) (hsymm : ∀ p q, N p q = N q p)
    (hdiag : ∀ p, N p p = 0)
    (hF : ∀ X : V → ZMod 3, (∀ k, X k = 1 ∨ X k = -1) →
      c + 2 * ∑ p, ∑ q, N p q * X p * X q ≠ 0) : HCond N := by
  intro p q r s hpq hpr hps hqr hqs hrs
  have hp4 : p ∉ ({q, r, s} : Finset V) := by simp [hpq, hpr, hps]
  have hq4 : q ∉ ({r, s} : Finset V) := by simp [hqr, hqs]
  have hr4 : r ∉ ({s} : Finset V) := by simp [hrs]
  apply H_ident (c + 2 * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, ∑ l ∈ ({p, q, r, s} : Finset V)ᶜ, N k l)
    (∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N p k) (∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N q k)
    (∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N r k) (∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N s k)
  intro a b c' d ha hb hc hd
  let X : V → ZMod 3 := fun k => if k = p then a else if k = q then b else
    if k = r then c' else if k = s then d else 1
  have hXc : ∀ k, X k = 1 ∨ X k = -1 := by
    intro k; simp only [X]; split_ifs
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · left; rfl
  have hXT : ∀ k, k ∉ ({p, q, r, s} : Finset V) → X k = 1 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [X, if_neg hk.1, if_neg hk.2.1, if_neg hk.2.2.1, if_neg hk.2.2.2]
  have hXp : X p = a := by simp [X]
  have hXq : X q = b := by simp [X, Ne.symm hpq]
  have hXr : X r = c' := by simp [X, Ne.symm hpr, Ne.symm hqr]
  have hXs : X s = d := by simp [X, Ne.symm hps, Ne.symm hqs, Ne.symm hrs]
  have h := hF X hXc
  rw [S_split N hsymm _ X hXT] at h
  simp only [Finset.sum_insert hp4, Finset.sum_insert hq4, Finset.sum_insert hr4,
    Finset.sum_singleton, hXp, hXq, hXr, hXs, hdiag, hsymm q p, hsymm r p, hsymm s p,
    hsymm r q, hsymm s q, hsymm s r] at h
  have h' : (c + 2 * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, ∑ l ∈ ({p, q, r, s} : Finset V)ᶜ, N k l) +
      4 * (a * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N p k + b * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N q k +
        c' * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N r k + d * ∑ k ∈ ({p, q, r, s} : Finset V)ᶜ, N s k) +
      4 * (N p q * a * b + N p r * a * c' + N p s * a * d + N q r * b * c' + N q s * b * d +
        N r s * c' * d) ≠ 0 := fun h0 => h (by linear_combination h0)
  rw [pow_two]; exact z3_sq_one _ h'

end expand

/-! ## Homogenization -/

/-- the homogeneous point `(1, x)` -/
def ext {n : ℕ} (x : Fin n → ZMod 3) : Option (Fin n) → ZMod 3
  | none => 1
  | some i => x i

/-- the homogenized coefficient matrix -/
noncomputable def Nmat {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) :
    Option (Fin n) → Option (Fin n) → ZMod 3
  | none, none => 0
  | none, some j => Q.coeff (Finsupp.single j 1)
  | some i, none => Q.coeff (Finsupp.single i 1)
  | some i, some j => offD Q i j

lemma Nmat_symm {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (p q : Option (Fin n)) :
    Nmat Q p q = Nmat Q q p := by
  cases p with
  | none => cases q <;> rfl
  | some i =>
    cases q with
    | none => rfl
    | some j =>
      simp only [Nmat, offD]
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), add_comm]

lemma Nmat_diag {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (p : Option (Fin n)) :
    Nmat Q p p = 0 := by
  cases p with
  | none => rfl
  | some i => simp [Nmat, offD]

lemma hom_eval {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (hml : ∀ m ∈ Q.support, ∀ i, m i ≤ 1)
    (hdeg : Q.totalDegree ≤ 2) {x : Fin n → ZMod 3} (hx : x ∈ signCube n) :
    Q.coeff 0 + 2 * ∑ p, ∑ q, Nmat Q p q * ext x p * ext x q = MvPolynomial.eval x Q := by
  rw [eval_cube Q hdeg hx]
  have h2 : ∀ i, Q.coeff (Finsupp.single i 2) = 0 := by
    intro i
    by_contra hc
    have := hml _ (MvPolynomial.mem_support_iff.2 hc) i
    simp at this
  simp only [h2, Finset.sum_const_zero, add_zero]
  simp only [Fintype.sum_option, Nmat, ext, mul_one, one_mul, zero_mul, zero_add,
    Finset.sum_add_distrib]
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination (∑ i, Q.coeff (Finsupp.single i 1) * x i) * h3

lemma hom_nonzero {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod 3)) (hml : ∀ m ∈ Q.support, ∀ i, m i ≤ 1)
    (hdeg : Q.totalDegree ≤ 2) (hnz : ∀ x ∈ signCube n, MvPolynomial.eval x Q ≠ 0)
    (X : Option (Fin n) → ZMod 3) (hX : ∀ k, X k = 1 ∨ X k = -1) :
    Q.coeff 0 + 2 * ∑ p, ∑ q, Nmat Q p q * X p * X q ≠ 0 := by
  rcases hX none with h1 | h1
  · have hx : (fun i => X (some i)) ∈ signCube n := fun i => hX (some i)
    have e : X = ext (fun i => X (some i)) := by
      funext p; cases p with
      | none => simp [ext, h1]
      | some i => rfl
    rw [e, hom_eval Q hml hdeg hx]
    exact hnz _ hx
  · have hx : (fun i => -X (some i)) ∈ signCube n := by
      intro i
      show -X (some i) = 1 ∨ -X (some i) = -1
      rcases hX (some i) with h | h
      · right; rw [h]
      · left; rw [h]; ring
    have e : (fun k => -X k) = ext (fun i => -X (some i)) := by
      funext p; cases p with
      | none => simp [ext, h1]
      | some i => rfl
    have e2 : ∑ p, ∑ q, Nmat Q p q * X p * X q =
        ∑ p, ∑ q, Nmat Q p q * (fun k => -X k) p * (fun k => -X k) q := by
      apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
    rw [e2, e, hom_eval Q hml hdeg hx]
    exact hnz _ hx

/-! ## The dichotomy for functions -/

theorem part1 {n : ℕ} (f : (Fin n → ZMod 3) → ZMod 3) (hf : HasMultilinearDegLE 2 f)
    (hnz : ∀ x ∈ signCube n, f x ≠ 0) :
    (∃ (L : AffineForm n) (e : ZMod 3), (e = 1 ∨ e = -1) ∧
        ∀ x ∈ signCube n, f x = e * (1 + AffineForm.eval L x ^ 2)) ∨ IsJunta 8 f := by
  classical
  obtain ⟨Q, hml, hdeg, hQf⟩ := hf
  have hnzQ : ∀ x ∈ signCube n, MvPolynomial.eval x Q ≠ 0 := fun x hx => by
    rw [hQf x hx]; exact hnz x hx
  have hsymm : ∀ p q, Nmat Q p q = Nmat Q q p := Nmat_symm Q
  have hdiag : ∀ p, Nmat Q p p = 0 := Nmat_diag Q
  have hF := hom_nonzero Q hml hdeg hnzQ
  have hH : HCond (Nmat Q) := derive_H (Nmat Q) (Q.coeff 0) hsymm hdiag hF
  have hS : SCond (Nmat Q) := derive_S (Nmat Q) (Q.coeff 0) hsymm hdiag hF
  let R : Finset (Option (Fin n)) := Finset.univ.filter (fun p => ∃ q, Nmat Q p q ≠ 0)
  have hR : ∀ p, p ∈ R ↔ ∃ q, Nmat Q p q ≠ 0 := by intro p; simp [R]
  by_cases h5 : 5 ≤ R.card
  · left
    have hcl := clique hsymm hdiag hH hS R hR h5
    obtain ⟨lam, l, hlam, hNl⟩ := rank_one hsymm hH R hR (by omega) hcl
    have he : -lam = 1 ∨ -lam = -1 := by
      rcases z3_unit lam hlam with h | h
      · right; rw [h]
      · left; rw [h]; ring
    refine ⟨(l none, fun i => l (some i)), -lam, he, ?_⟩
    -- the homogenized identity
    have hsq : ∀ X : Option (Fin n) → ZMod 3, (∀ t, X t = 1 ∨ X t = -1) →
        Q.coeff 0 + 2 * ∑ p, ∑ q, Nmat Q p q * X p * X q =
          -lam * (1 + (∑ p, l p * X p) ^ 2) +
            (Q.coeff 0 - 2 * lam * (∑ p, l p * l p) + lam) := by
      intro X hX
      have hX2 : ∀ t, X t * X t = 1 := by
        intro t; rcases hX t with h | h <;> rw [h] <;> ring
      have e1 : ∀ p, ∑ q, Nmat Q p q * X p * X q =
          lam * (l p * X p) * ∑ q, l q * X q - lam * (l p * l p) := by
        intro p
        rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ p),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
        have : ∀ q ∈ Finset.univ.erase p, Nmat Q p q * X p * X q =
            lam * (l p * X p) * (l q * X q) := by
          intro q hq
          rw [hNl p q (Ne.symm (Finset.ne_of_mem_erase hq))]; ring
        rw [Finset.sum_congr rfl this, hdiag]
        have hp2 := hX2 p
        linear_combination (-(lam * l p * l p)) * hp2
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (lam * (∑ p, l p * X p) ^ 2) * h3
    -- the constant is zero
    have hk : Q.coeff 0 - 2 * lam * (∑ p, l p * l p) + lam = 0 := by
      obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < R.card)
      have hN12 := hcl p1 hp1 p2 hp2 h12
      rw [hNl p1 p2 h12] at hN12
      have hl1 : l p1 ≠ 0 := fun h => hN12 (by rw [h]; ring)
      have hl2 : l p2 ≠ 0 := fun h => hN12 (by rw [h]; ring)
      have hval : ∀ a b : ZMod 3, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
          -lam * (1 + (l p1 * a + l p2 * b + ∑ t ∈ ({p1, p2} : Finset (Option (Fin n)))ᶜ, l t) ^ 2)
            + (Q.coeff 0 - 2 * lam * (∑ p, l p * l p) + lam) ≠ 0 := by
        intro a b ha hb
        let X : Option (Fin n) → ZMod 3 := fun t => if t = p1 then a else if t = p2 then b else 1
        have hXc : ∀ t, X t = 1 ∨ X t = -1 := by
          intro t; simp only [X]; split_ifs
          · exact ha
          · exact hb
          · left; rfl
        have hXT : ∀ t, t ∉ ({p1, p2} : Finset (Option (Fin n))) → X t = 1 := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
          simp only [X, if_neg ht.1, if_neg ht.2]
        have hXp : X p1 = a := by simp [X]
        have hXq : X p2 = b := by simp [X, Ne.symm h12]
        have h := hF X hXc
        rw [hsq X hXc, L_split l _ X hXT, Finset.sum_pair h12, hXp, hXq] at h
        exact h
      have hy : ∀ y : ZMod 3, ∃ a b : ZMod 3, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
          l p1 * a + l p2 * b + ∑ t ∈ ({p1, p2} : Finset (Option (Fin n)))ᶜ, l t = y := by
        intro y
        rcases z3_cover (∑ t ∈ ({p1, p2} : Finset (Option (Fin n)))ᶜ, l t) (l p1) (l p2) y hl1 hl2
          with h | h | h | h
        · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [← h]; ring⟩
        · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by rw [← h]; ring⟩
        · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by rw [← h]; ring⟩
        · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by rw [← h]; ring⟩
      obtain ⟨a0, b0, ha0, hb0, e0⟩ := hy 0
      obtain ⟨a1, b1, ha1, hb1, e1⟩ := hy 1
      have k0 := hval a0 b0 ha0 hb0
      have k1 := hval a1 b1 ha1 hb1
      rw [e0] at k0
      rw [e1] at k1
      exact z3_k (-lam) _ he (fun h => k0 (by linear_combination h))
        (fun h => k1 (by linear_combination h))
    intro x hx
    have hxc : ∀ t, ext x t = 1 ∨ ext x t = -1 := by
      intro t; cases t with
      | none => left; rfl
      | some i => exact hx i
    rw [← hQf x hx, ← hom_eval Q hml hdeg hx, hsq _ hxc, hk, add_zero]
    congr 3
    simp only [Fintype.sum_option, ext, AffineForm.eval, mul_one]
  · right
    refine ⟨Finset.univ.filter (fun i : Fin n => some i ∈ R), ?_, ?_⟩
    · have : (Finset.univ.filter (fun i : Fin n => some i ∈ R)).card ≤ R.card := by
        apply Finset.card_le_card_of_injOn some
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
          exact hi
        · intro i _ j _ h
          exact Option.some_injective _ h
      omega
    · intro x hx y hy hxy
      rw [← hQf x hx, ← hQf y hy, ← hom_eval Q hml hdeg hx, ← hom_eval Q hml hdeg hy]
      congr 2
      apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
      by_cases hpq : Nmat Q p q = 0
      · rw [hpq]; ring
      · have hp : p ∈ R := (hR p).2 ⟨q, hpq⟩
        have hq : q ∈ R := (hR q).2 ⟨p, by rw [hsymm]; exact hpq⟩
        have eR : ∀ t, t ∈ R → ext x t = ext y t := by
          intro t ht
          cases t with
          | none => rfl
          | some i =>
            exact hxy i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht)
        rw [eR p hp, eR q hq]

/-! ## Listed factors -/

lemma pow_cube (a : ZMod 3) (ha : a = 1 ∨ a = -1) (e : ℕ) : a ^ e = if Odd e then a else 1 := by
  rcases ha with rfl | rfl
  · simp
  · split_ifs with h
    · exact h.neg_one_pow
    · rw [Nat.not_odd_iff_even] at h; exact h.neg_one_pow

lemma listed_hasDeg {n : ℕ} (l : ListedFactor n)
    (hl : ∀ m ∈ l, (Finset.univ.filter fun i => Odd (m.exps i)).card ≤ 2) :
    HasMultilinearDegLE 2 (ListedFactor.eval l) := by
  classical
  let s : ListedMonomial n → Finset (Fin n) := fun m => Finset.univ.filter fun i => Odd (m.exps i)
  let term : ListedMonomial n → MvPolynomial (Fin n) (ZMod 3) :=
    fun m => MvPolynomial.monomial (∑ i ∈ s m, Finsupp.single i 1) m.coeff
  have hdv : ∀ m : ListedMonomial n, ∀ i,
      (∑ j ∈ s m, Finsupp.single j 1 : Fin n →₀ ℕ) i = if Odd (m.exps i) then 1 else 0 := by
    intro m i
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, s]
    rw [Finset.sum_ite_eq']
    simp
  have hsupp : ∀ l' : List (ListedMonomial n), (∀ m ∈ l', (s m).card ≤ 2) →
      ∀ d ∈ ((l'.map term).sum).support, (∀ i, d i ≤ 1) ∧ (d.sum fun _ e => e) ≤ 2 := by
    intro l'
    induction l' with
    | nil => intro _ d hd; simp at hd
    | cons m t ih =>
      intro hmt d hd
      rw [List.map_cons, List.sum_cons] at hd
      rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
      · have hd' : d = ∑ i ∈ s m, Finsupp.single i 1 := by
          have := MvPolynomial.support_monomial_subset h
          simpa using this
        subst hd'
        constructor
        · intro i
          rw [hdv m i]
          split_ifs <;> omega
        · have : ((∑ i ∈ s m, Finsupp.single i 1 : Fin n →₀ ℕ).sum fun _ e => e) = (s m).card := by
            change Finsupp.degree _ = _
            rw [map_sum]; simp
          rw [this]; exact hmt m (List.mem_cons_self ..)
      · exact ih (fun m' hm' => hmt m' (List.mem_cons_of_mem _ hm')) d h
  refine ⟨(l.map term).sum, fun d hd => (hsupp l hl d hd).1, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_le (fun d hd => (hsupp l hl d hd).2)
  · intro x hx
    rw [map_list_sum, List.map_map]
    unfold ListedFactor.eval
    congr 1
    apply List.map_congr_left
    intro m _
    simp only [Function.comp_apply, term]
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [hdv m i, pow_cube (x i) (hx i) (m.exps i)]
    split_ifs <;> simp

end P2M_93222123

theorem solution {n : ℕ} :
    (∀ f : (Fin n → ZMod 3) → ZMod 3, HasMultilinearDegLE 2 f → (∀ x ∈ signCube n, f x ≠ 0) →
      (∃ (L : AffineForm n) (e : ZMod 3), (e = 1 ∨ e = -1) ∧
        ∀ x ∈ signCube n, f x = e * (1 + AffineForm.eval L x ^ 2)) ∨ IsJunta 8 f) ∧
    (∀ l : ListedFactor n,
      (∀ m ∈ l, (Finset.univ.filter fun i => Odd (m.exps i)).card ≤ 2) →
      (∀ x ∈ signCube n, ListedFactor.eval l x ≠ 0) →
      (∃ (L : AffineForm n) (e : ZMod 3), (e = 1 ∨ e = -1) ∧
        ∀ x ∈ signCube n, ListedFactor.eval l x = e * (1 + AffineForm.eval L x ^ 2)) ∨
        IsJunta 8 (ListedFactor.eval l)) :=
  ⟨fun f hf hnz => P2M_93222123.part1 f hf hnz,
    fun l hl hnz => P2M_93222123.part1 _ (P2M_93222123.listed_hasDeg l hl) hnz⟩
