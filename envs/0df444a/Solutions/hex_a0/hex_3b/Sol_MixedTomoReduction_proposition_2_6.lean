-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:23.013111+00:00
-- url     : https://prove2.me/submissions/e2e71f20-e8fa-4e11-b171-c4ad68b4ef8f

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-! ### The group-algebra side -/

/-- `Σ π` over the permutations of `Fin n` fixing every point `x` with `t ≤ x`. -/
noncomputable def p26S (n t : ℕ) : SymAlg n :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ x : Fin n, t ≤ x.val → π x = x),
    perm π

/-- The factor `e + X_{i+1}` (registers indexed from `0`), and `e` out of range. -/
noncomputable def p26g (n i : ℕ) : SymAlg n :=
  if h : i < n then 1 + jm n ⟨i, h⟩ else 1

lemma p26_perm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : perm σ * perm τ = perm (σ * τ) := by
  unfold perm; rw [← map_mul]

/-- `(e + X_{t+1}) · Σ_{π ∈ S_t} π = Σ_{π ∈ S_{t+1}} π`. -/
lemma p26_step (n t : ℕ) (ht : t < n) :
    (1 + jm n ⟨t, ht⟩) * p26S n t = p26S n (t + 1) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Fin n, T = ⟨t, ht⟩ := ⟨_, rfl⟩
  have hTv : T.val = t := by rw [hT]
  rw [← hT]
  have h1 : (1 : SymAlg n) + jm n T =
      ∑ j ∈ insert T (Finset.univ.filter (· < T)), perm (Equiv.swap j T) := by
    rw [Finset.sum_insert (by simp), Equiv.swap_self]
    rfl
  rw [h1, p26S, p26S, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => Equiv.swap p.1 T * p.2)
    (fun π => (π T, Equiv.swap (π T) T * π)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    obtain ⟨hj, hσ⟩ := hp
    have hjv : j.val ≤ t := by
      rcases hj with rfl | hj
      · exact hTv.le
      · exact (Fin.lt_def.1 hj).le.trans hTv.le
    intro x hx
    rw [Equiv.Perm.mul_apply, hσ x (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega)
      (fun h => by subst h; omega)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hπT : (π T).val ≤ t := by
      by_contra hc
      push Not at hc
      have h2 := hπ (π T) (by omega)
      have h3 : π T = T := π.injective h2
      rw [h3] at hc; omega
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge (π T).val t with h | h
      · right; exact Fin.lt_def.2 (by omega)
      · left; exact Fin.ext (by omega)
    · intro x hx
      rw [Equiv.Perm.mul_apply]
      rcases Nat.lt_or_ge t x.val with h | h
      · rw [hπ x (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (fun h' => by rw [h'] at h; omega)
          (fun h' => by rw [h'] at h; omega)
      · have hxT : x = T := Fin.ext (by omega)
        rw [hxT, Equiv.swap_apply_left]
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have hσT : σ T = T := hp.2 T (by omega)
    simp only [Equiv.Perm.mul_apply, hσT, Equiv.swap_apply_right, Equiv.swap_mul_self_mul]
  · intro π _
    simp only [Equiv.swap_mul_self_mul]
  · rintro ⟨j, σ⟩ _
    exact p26_perm_mul _ _

/-- Telescoping the scaled factors:
`((e+X_{t+k})/(t+k)) ⋯ ((e+X_{t+1})/(t+1)) · Σ_{S_t} = (t!/(t+k)!) Σ_{S_{t+k}}`. -/
lemma p26_list (n t : ℕ) : ∀ k, t + k ≤ n →
    (List.ofFn fun j : Fin k =>
        ((t + k - j.val : ℕ) : ℂ)⁻¹ • p26g n (t + k - 1 - j.val)).prod * p26S n t =
      ((t.factorial : ℂ) / ((t + k).factorial : ℂ)) • p26S n (t + k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.ofFn_zero, List.prod_nil, one_mul, Nat.add_zero]
    rw [div_self (by exact_mod_cast Nat.factorial_ne_zero _), one_smul]
  | succ k ih =>
    intro hk
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    have e : (fun i : Fin k => ((t + (k + 1) - (Fin.succ i).val : ℕ) : ℂ)⁻¹ •
        p26g n (t + (k + 1) - 1 - (Fin.succ i).val)) =
        fun j : Fin k => ((t + k - j.val : ℕ) : ℂ)⁻¹ • p26g n (t + k - 1 - j.val) := by
      funext i
      simp only [Fin.val_succ]
      have h1 : t + (k + 1) - (i.val + 1) = t + k - i.val := by omega
      have h2 : t + (k + 1) - 1 - (i.val + 1) = t + k - 1 - i.val := by omega
      rw [h1, h2]
    rw [e, ih (by omega)]
    simp only [Fin.val_zero, Nat.sub_zero]
    rw [show t + (k + 1) - 1 = t + k by omega, p26g, dif_pos (by omega)]
    rw [smul_mul_assoc, mul_smul_comm, p26_step n (t + k) (by omega), smul_smul]
    rw [show t + (k + 1) = t + k + 1 by omega]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have h3 : ((t + k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h4 : ((t + k : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t + k)
    push_cast at h4
    field_simp

lemma p26_jmUpperScaled (m k : ℕ) :
    jmUpperScaled m k * p26S (m + k) m =
      ((m.factorial : ℂ) / ((m + k).factorial : ℂ)) • symSum (m + k) := by
  have h := p26_list (m + k) m k le_rfl
  have hJ : jmUpperScaled m k = (List.ofFn fun j : Fin k =>
        ((m + k - j.val : ℕ) : ℂ)⁻¹ • p26g (m + k) (m + k - 1 - j.val)).prod := by
    unfold jmUpperScaled
    congr 2
    funext j
    rw [p26g, dif_pos (by have := j.isLt; omega)]
  rw [hJ, h]
  congr 1
  unfold p26S symSum
  congr 1
  apply Finset.filter_true_of_mem
  intro π _ x hx
  exact absurd x.isLt (by omega)

/-! ### Permutation operators -/

lemma p26_permMatrix_apply {a : Type} [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Word a n) :
    permMatrix (a := a) n π i j = if i ∘ π = j then 1 else 0 := by
  unfold permMatrix
  by_cases h : i ∘ π = j
  · rw [if_pos h, if_pos]
    subst h
    funext x
    simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    subst h'
    funext x
    simp

lemma p26_permMatrix_one {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permMatrix (a := a) n 1 = 1 := by
  ext i j
  rw [p26_permMatrix_apply, Matrix.one_apply]
  simp

lemma p26_permMatrix_mul {a : Type} [Fintype a] [DecidableEq a] (n : ℕ)
    (g h : Equiv.Perm (Fin n)) :
    permMatrix (a := a) n (g * h) = permMatrix n g * permMatrix n h := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [p26_permMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Equiv.Perm.coe_mul]
  rfl

/-- `π ↦ P(π)` as a monoid homomorphism. -/
noncomputable def p26Hom (a : Type) [Fintype a] [DecidableEq a] (n : ℕ) :
    Equiv.Perm (Fin n) →* Op (Word a n) where
  toFun := permMatrix n
  map_one' := p26_permMatrix_one n
  map_mul' := p26_permMatrix_mul n

lemma p26_permAction_eq {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (x : SymAlg n) :
    permAction (a := a) x =
      MonoidAlgebra.lift ℂ (Op (Word a n)) (Equiv.Perm (Fin n)) (p26Hom a n) x := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · rfl
  · intro i; simp

lemma p26_permAction_mul {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (x y : SymAlg n) :
    permAction (a := a) (x * y) = permAction x * permAction y := by
  simp only [p26_permAction_eq, map_mul]

lemma p26_permAction_smul {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (c : ℂ)
    (x : SymAlg n) : permAction (a := a) (c • x) = c • permAction x := by
  simp only [p26_permAction_eq, map_smul]

lemma p26_permAction_sum {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    (s : Finset (Equiv.Perm (Fin n))) :
    permAction (a := a) (∑ π ∈ s, perm π) = ∑ π ∈ s, permMatrix n π := by
  rw [p26_permAction_eq, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold perm
  rw [MonoidAlgebra.lift_of]
  rfl

/-! ### Embedding `S_m` into `S_{m+k}` -/

/-- `Fin m` as the first `m` points of `Fin (m + k)`. -/
def p26e (m k : ℕ) : Fin m ≃ {x : Fin (m + k) // x.val < m} where
  toFun y := ⟨Fin.castAdd k y, by simp⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv y := by ext; simp
  right_inv x := by ext; simp

/-- A permutation of the first `m` registers, extended by the identity on the last `k`. -/
def p26ext (m k : ℕ) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + k)) :=
  (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin (m + k) => x.val < m)
    (Equiv.permCongr (p26e m k) p)).1

lemma p26ext_castAdd (m k : ℕ) (p : Equiv.Perm (Fin m)) (y : Fin m) :
    p26ext m k p (Fin.castAdd k y) = Fin.castAdd k (p y) := by
  unfold p26ext
  rw [Equiv.Perm.subtypeEquivSubtypePerm_apply_of_mem _ (by simp)]
  rw [Equiv.permCongr_apply]
  rfl

lemma p26ext_natAdd (m k : ℕ) (p : Equiv.Perm (Fin m)) (z : Fin k) :
    p26ext m k p (Fin.natAdd m z) = Fin.natAdd m z := by
  unfold p26ext
  rw [Equiv.Perm.subtypeEquivSubtypePerm_apply_of_not_mem _ (by simp)]

lemma p26_tensorAppend_permMatrix (d m k : ℕ) (p : Equiv.Perm (Fin m)) :
    tensorAppend (permMatrix (a := Fin d) m p) (1 : Op (Word (Fin d) k)) =
      permMatrix (m + k) (p26ext m k p) := by
  ext i j
  unfold tensorAppend
  rw [p26_permMatrix_apply, p26_permMatrix_apply, Matrix.one_apply]
  have key : i ∘ (p26ext m k p) = j ↔
      ((fun t => i (Fin.castAdd k t)) ∘ p = fun t => j (Fin.castAdd k t)) ∧
        ((fun t => i (Fin.natAdd m t)) = fun t => j (Fin.natAdd m t)) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext y
        have := congrFun h (Fin.castAdd k y)
        simp only [Function.comp_apply, p26ext_castAdd] at this
        simpa using this
      · funext z
        have := congrFun h (Fin.natAdd m z)
        simp only [Function.comp_apply, p26ext_natAdd] at this
        exact this
    · rintro ⟨h1, h2⟩
      funext x
      refine Fin.addCases (fun y => ?_) (fun z => ?_) x
      · have := congrFun h1 y
        simp only [Function.comp_apply] at this ⊢
        rw [p26ext_castAdd]
        exact this
      · have := congrFun h2 z
        simp only [Function.comp_apply] at this ⊢
        rw [p26ext_natAdd]
        exact this
  by_cases h : i ∘ (p26ext m k p) = j
  · rw [if_pos h, if_pos (key.1 h).1, if_pos (key.1 h).2, one_mul]
  · rw [if_neg h]
    by_cases h1 : (fun t => i (Fin.castAdd k t)) ∘ p = fun t => j (Fin.castAdd k t)
    · rw [if_pos h1, one_mul, if_neg]
      intro h2
      exact h (key.2 ⟨h1, h2⟩)
    · rw [if_neg h1, zero_mul]

lemma p26_sum_ext (d m k : ℕ) :
    ∑ p : Equiv.Perm (Fin m), permMatrix (a := Fin d) (m + k) (p26ext m k p) =
      permAction (a := Fin d) (p26S (m + k) m) := by
  classical
  rw [p26S, p26_permAction_sum]
  rw [Finset.sum_subtype (p := fun f : Equiv.Perm (Fin (m + k)) =>
      ∀ a : Fin (m + k), ¬ (a.val < m) → f a = a)]
  · refine Fintype.sum_equiv ((Equiv.permCongr (p26e m k)).trans
      (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin (m + k) => x.val < m))) _ _ ?_
    intro p
    rfl
  · intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

end MixedTomoReduction

open MixedTomoReduction

/-- Proposition 2.6 (p. 17), with `n = m + k`: for `n ≥ 2` and `1 ≤ m ≤ n`,
`Π^{n,d}_sym = ((e + Xₙ)/n) ⋯ ((e + X_{m+1})/(m+1)) · Π^{m,d}_sym ⊗ I_d^{⊗(n−m)}`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d m k : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ m + k) :
    symProjector (Fin d) (m + k) =
      permAction (jmUpperScaled m k) *
        tensorAppend (symProjector (Fin d) m) (1 : Op (Word (Fin d) k)) := by
  have hT : tensorAppend (symProjector (Fin d) m) (1 : Op (Word (Fin d) k)) =
      ((m.factorial : ℂ)⁻¹) • permAction (a := Fin d) (p26S (m + k) m) := by
    rw [← p26_sum_ext]
    simp_rw [← p26_tensorAppend_permMatrix]
    unfold symProjector
    ext i j
    simp only [tensorAppend, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  rw [hT, mul_smul_comm, ← p26_permAction_mul, p26_jmUpperScaled, p26_permAction_smul,
    smul_smul]
  unfold symProjector symSum
  rw [p26_permAction_sum]
  congr 1
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
