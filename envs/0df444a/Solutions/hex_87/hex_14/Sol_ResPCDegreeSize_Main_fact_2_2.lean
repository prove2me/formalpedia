-- Prove2me | solution 1 for ResPCDegreeSize.Main.fact_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:13.838575+00:00
-- url     : https://prove2.me/submissions/d4a1c1e2-3406-4bd2-95c5-fe55ae98fd64

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxF22

theorem mono {n p : ℕ} {Q : Set (Poly n p)} {D E : ℕ}
    (hDE : D ≤ E) {f : Poly n p} (h : PCDerivable Q D f) : PCDerivable Q E f := by
  induction h with
  | ax hf hd => exact .ax hf (hd.trans hDE)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hDE)

theorem squash_apply {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) : squash m i = min (m i) 1 := by
  simp [squash]

theorem ML_multilinear {n p : ℕ} (f : Poly n p) : IsMultilinear (ML f) := by
  classical
  intro m hm i
  unfold ML at hm
  obtain ⟨m', -, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have := support_monomial_subset hm'
  rw [Finset.mem_singleton] at this
  subst this
  rw [squash_apply]; exact min_le_right _ _

theorem cube_pow {p : ℕ} (b : Bool) (e : ℕ) :
    ((if b then 1 else 0 : ZMod p)) ^ e = (if b then 1 else 0 : ZMod p) ^ (min e 1) := by
  cases b <;> rcases e with _ | e <;> simp

theorem eval_monomial_squash {n p : ℕ} (a : Fin n → Bool) (m : Fin n →₀ ℕ)
    (c : ZMod p) :
    eval (cubePoint p a) (monomial (squash m) c) = eval (cubePoint p a) (monomial m c) := by
  simp only [eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [squash_apply, cubePoint]; exact (cube_pow (a i) (m i)).symm

theorem eval_ML {n p : ℕ} (f : Poly n p) (a : Fin n → Bool) :
    eval (cubePoint p a) (ML f) = eval (cubePoint p a) f := by
  unfold ML
  rw [map_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => eval_monomial_squash a m _

theorem multilinear_sub {n p : ℕ} {g h : Poly n p} (hg : IsMultilinear g)
    (hh : IsMultilinear h) : IsMultilinear (g - h) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (support_sub _ g h hm) with h1 | h1
  exacts [hg m h1 i, hh m h1 i]

theorem multilinear_eq_zero {n p : ℕ} [Fact p.Prime] {u : Poly n p} (hu : IsMultilinear u)
    (hz : ∀ a, eval (cubePoint p a) u = 0) : u = 0 := by
  classical
  apply eq_zero_of_eval_zero_at_prod_finset u (fun _ => ({0, 1} : Finset (ZMod p)))
  · intro i
    have h2 : ({0, 1} : Finset (ZMod p)).card = 2 := Finset.card_pair zero_ne_one
    rw [h2, degreeOf_lt_iff (by norm_num)]
    intro m hm; have := hu m hm i; omega
  · intro x hx
    have : x = cubePoint p (fun i => decide (x i = 1)) := by
      funext i
      rcases (by simpa using hx i : x i = 0 ∨ x i = 1) with h | h <;> simp [cubePoint, h]
    rw [this]; exact hz _

theorem sum_eq {n : ℕ} (m : Fin n →₀ ℕ) : (m.sum fun _ e => e) = ∑ i, m i :=
  Finsupp.sum_fintype _ _ (by simp)

theorem sum_eq' {n : ℕ} (m : Fin n →₀ ℕ) : (m.sum fun _ => id) = ∑ i, m i :=
  Finsupp.sum_fintype _ _ (by simp)

theorem totalDegree_ML {n p : ℕ} (f : Poly n p) : (ML f).totalDegree ≤ f.totalDegree := by
  unfold ML
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [sum_eq', sum_eq]
  exact Finset.sum_le_sum fun i _ => by rw [squash_apply]; exact min_le_left _ _

theorem key {n p : ℕ} [Fact p.Prime] : ∀ k : ℕ, ∀ m : Fin n →₀ ℕ, ∑ i, m i = k →
    monomial m (1 : ZMod p) - monomial (squash m) 1 ∈ CD (boolAxioms n p) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hm
  by_cases hall : ∀ i, m i ≤ 1
  · have : squash m = m := by
      ext i; rw [squash_apply]; have := hall i; omega
    rw [this, sub_self]; exact Submodule.zero_mem _
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  set m2 := m - Finsupp.single i 2 with hm2
  have hmeq : m = m2 + Finsupp.single i 2 := by
    ext j
    simp only [hm2, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hsum2 : ∑ j, m2 j + 2 = k := by
    rw [← hm, hmeq]
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  set m1 := m2 + Finsupp.single i 1 with hm1
  have hsq : squash m1 = squash m := by
    ext j
    rw [squash_apply, squash_apply, hmeq]
    simp only [hm1, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hsum1 : ∑ j, m1 j = k - 1 := by
    simp only [hm1, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    omega
  have h1 := ih (k - 1) (by omega) m1 hsum1
  rw [hsq] at h1
  have h1' : monomial m1 (1 : ZMod p) - monomial (squash m) 1 ∈ CD (boolAxioms n p) k :=
    mono (by omega) h1
  -- monomial m - monomial m1 = monomial m2 * (X i ^ 2 - X i)
  have hax : PCDerivable (boolAxioms n p) 2 ((X i : Poly n p) ^ 2 - X i) := by
    refine .ax ⟨i, rfl⟩ ?_
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by simp)
    · simp
  have hprod := (fact_2_1 (boolAxioms n p) 2).1 _ (monomial m2 (1 : ZMod p)) hax
  have hdeg : max 2 (((X i : Poly n p) ^ 2 - X i).totalDegree +
      (monomial m2 (1 : ZMod p)).totalDegree) ≤ k := by
    apply max_le (by omega)
    have e1 : ((X i : Poly n p) ^ 2 - X i).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans (by simp)) (by simp))
    have e2 : (monomial m2 (1 : ZMod p)).totalDegree ≤ ∑ j, m2 j :=
      (totalDegree_monomial_le _ _).trans (by rw [sum_eq'])
    omega
  have h2 : ((X i : Poly n p) ^ 2 - X i) * monomial m2 1 ∈ CD (boolAxioms n p) k :=
    mono hdeg hprod
  have hid : monomial m (1 : ZMod p) - monomial (squash m) 1 =
      ((X i : Poly n p) ^ 2 - X i) * monomial m2 1 +
        (monomial m1 (1 : ZMod p) - monomial (squash m) 1) := by
    have a1 : monomial m (1 : ZMod p) = X i ^ 2 * monomial m2 1 := by
      rw [hmeq, X_pow_eq_monomial, monomial_mul, one_mul, add_comm]
    have a2 : monomial m1 (1 : ZMod p) = X i * monomial m2 1 := by
      rw [hm1, X, monomial_mul, one_mul, add_comm]
    rw [a1, a2]; ring
  rw [hid]
  exact Submodule.add_mem _ h2 h1'

theorem deriv_ML {n p : ℕ} [Fact p.Prime] (f : Poly n p) :
    PCDerivable (boolAxioms n p) f.totalDegree (f - ML f) := by
  show f - ML f ∈ CD (boolAxioms n p) f.totalDegree
  have heq : f - ML f = ∑ m ∈ f.support,
      C (coeff m f) * (monomial m (1 : ZMod p) - monomial (squash m) 1) := by
    unfold ML
    nth_rewrite 1 [f.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
  rw [heq]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have := key (p := p) (∑ i, m i) m rfl
  refine mono ?_ this
  rw [← sum_eq]; exact le_totalDegree hm

theorem fact22 {n p : ℕ} [Fact p.Prime] (f : Poly n p) :
    IsMultilinear (ML f) ∧
    (∀ a : Fin n → Bool, eval (cubePoint p a) (ML f) = eval (cubePoint p a) f) ∧
    (∀ g : Poly n p, IsMultilinear g →
      (∀ a : Fin n → Bool, eval (cubePoint p a) g = eval (cubePoint p a) f) → g = ML f) ∧
    (ML f).totalDegree ≤ f.totalDegree ∧
    PCDerivable (boolAxioms n p) f.totalDegree (f - ML f) := by
  refine ⟨ML_multilinear f, eval_ML f, ?_, totalDegree_ML f, deriv_ML f⟩
  intro g hg hag
  have := multilinear_eq_zero (multilinear_sub hg (ML_multilinear f))
    (fun a => by rw [map_sub, hag, eval_ML, sub_self])
  exact sub_eq_zero.mp this

end ResPCDegreeSize.AuxF22

theorem solution {n p : ℕ} [Fact p.Prime] (f : Poly n p) :
    IsMultilinear (ML f) ∧
    (∀ a : Fin n → Bool, eval (cubePoint p a) (ML f) = eval (cubePoint p a) f) ∧
    (∀ g : Poly n p, IsMultilinear g →
      (∀ a : Fin n → Bool, eval (cubePoint p a) g = eval (cubePoint p a) f) → g = ML f) ∧
    (ML f).totalDegree ≤ f.totalDegree ∧
    PCDerivable (boolAxioms n p) f.totalDegree (f - ML f) :=
  ResPCDegreeSize.AuxF22.fact22 f
