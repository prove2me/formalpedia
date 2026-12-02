-- Prove2me | solution 1 for SymCircMM.proposition_2_11_abelian_transitive_subgroups
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:57:47.966817+00:00
-- url     : https://prove2.me/submissions/43e79fb0-baa5-4184-9693-a90d8e9e851d

import Mathlib
import Definitions.hex_56.hex_4f.Def_SymCircMM_treeAut

section
set_option autoImplicit false

namespace SymCircMM.Dev.P211

open SymCircMM

def N {k : ℕ} (x : Leaf k) : ℕ := ∑ t : Fin k, if x t then 2 ^ t.val else 0

theorem N_lt : ∀ {k : ℕ} (x : Leaf k), N x < 2 ^ k
  | 0, x => by simp [N]
  | k + 1, x => by
    have h := N_lt (fun t : Fin k => x t.castSucc)
    have : N x = N (fun t : Fin k => x t.castSucc) + (if x (Fin.last k) then 2 ^ k else 0) := by
      simp [N, Fin.sum_univ_castSucc]
    rw [this, pow_succ]
    split_ifs <;> omega

theorem testBit_N : ∀ {k : ℕ} (x : Leaf k) (t : Fin k), (N x).testBit t.val = x t
  | 0, x, t => t.elim0
  | k + 1, x, t => by
    have h := N_lt (fun t : Fin k => x t.castSucc)
    have e : N x = N (fun t : Fin k => x t.castSucc) + (if x (Fin.last k) then 2 ^ k else 0) := by
      simp [N, Fin.sum_univ_castSucc]
    rw [e]
    by_cases ht : t.val < k
    · have ih := testBit_N (fun t : Fin k => x t.castSucc) ⟨t.val, ht⟩
      have : t = (⟨t.val, ht⟩ : Fin k).castSucc := rfl
      rw [this]
      simp only [Fin.val_castSucc] at ih ⊢
      by_cases hl : x (Fin.last k) = true
      · simp only [hl, if_true]
        rw [add_comm, Nat.testBit_two_pow_add_gt ht]; exact ih
      · simp only [hl, if_false, add_zero]; exact ih
    · have : t = Fin.last k := Fin.ext (by have := t.isLt; simp; omega)
      subst this
      simp only [Fin.val_last]
      by_cases hl : x (Fin.last k) = true
      · simp only [hl, if_true]
        rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]; simp
      · have hl' : x (Fin.last k) = false := by simpa using hl
        simp only [hl', Bool.false_eq_true, if_false, add_zero]
        rw [Nat.testBit_lt_two_pow h]

theorem agree_iff {k : ℕ} (i : ℕ) (hi : i ≤ k) (x y : Leaf k) :
    AgreeUpTo i x y ↔ N x % 2 ^ i = N y % 2 ^ i := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hs : s < i
    · have := h ⟨s, by omega⟩ hs
      have h1 := testBit_N x ⟨s, by omega⟩
      have h2 := testBit_N y ⟨s, by omega⟩
      simp only at h1 h2
      simp [hs, h1, h2, this]
    · simp [hs]
  · intro h t ht
    have := congrArg (fun n => n.testBit t.val) h
    simp only [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, testBit_N] at this
    exact this

def eqv (k : ℕ) : Leaf k ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem eqv_val {k : ℕ} (x : Leaf k) : (eqv k x).val = N x := by
  simp only [eqv, Equiv.trans_apply, finFunctionFinEquiv_apply, N]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases h : x t <;> simp [h, finTwoEquiv]

def tr {k : ℕ} (c : Fin (2 ^ k)) : Equiv.Perm (Leaf k) :=
  (eqv k).symm.permCongr (Equiv.addRight c)

theorem tr_apply {k : ℕ} (c : Fin (2 ^ k)) (x : Leaf k) :
    tr c x = (eqv k).symm (eqv k x + c) := by
  simp [tr, Equiv.permCongr_apply]

theorem N_tr {k : ℕ} (c : Fin (2 ^ k)) (x : Leaf k) :
    N (tr c x) = (N x + c.val) % 2 ^ k := by
  rw [← eqv_val, tr_apply, Equiv.apply_symm_apply, Fin.val_add, eqv_val]

theorem tr_mem {k : ℕ} (c : Fin (2 ^ k)) : tr c ∈ treeAut k := by
  intro i x y
  have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
  rw [agree_iff _ hi, agree_iff _ hi, N_tr, N_tr,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hi), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hi)]
  exact ⟨fun h => Nat.ModEq.add_right _ h, fun h => Nat.ModEq.add_right_cancel' _ h⟩

def φ (k : ℕ) : Multiplicative (Fin (2 ^ k)) →* Equiv.Perm (Leaf k) where
  toFun c := tr (Multiplicative.toAdd c)
  map_one' := by ext x; simp [tr_apply]
  map_mul' a b := by
    ext x
    simp only [tr_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, toAdd_mul]
    rw [add_assoc, add_comm (Multiplicative.toAdd b)]

theorem φ_inj (k : ℕ) : Function.Injective (φ k) := by
  intro a b h
  have := congrArg (fun g => eqv k (g ((eqv k).symm 0))) h
  simpa [φ, tr_apply] using this

def flipB {k : ℕ} (b : Fin k → ZMod 2) : Equiv.Perm (Leaf k) :=
  Function.Involutive.toPerm (fun x t => xor (x t) (decide (b t = 1))) (by
    intro x; funext t; simp)

theorem flipB_apply {k : ℕ} (b : Fin k → ZMod 2) (x : Leaf k) (t : Fin k) :
    flipB b x t = xor (x t) (decide (b t = 1)) := rfl

def ψ (k : ℕ) : Multiplicative (Fin k → ZMod 2) →* Equiv.Perm (Leaf k) where
  toFun c := flipB (Multiplicative.toAdd c)
  map_one' := by ext x t; simp [flipB_apply]
  map_mul' a b := by
    ext x t
    simp only [flipB_apply, Equiv.Perm.mul_apply, toAdd_mul, Pi.add_apply]
    have : ∀ (u : Bool) (p q : ZMod 2),
        xor u (decide (p + q = 1)) = xor (xor u (decide (q = 1))) (decide (p = 1)) := by decide
    exact this _ _ _

theorem ψ_inj (k : ℕ) : Function.Injective (ψ k) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  funext t
  have := congrArg (fun g => g (fun _ => false) t) h
  simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, flipB_apply] at this
  revert this
  generalize Multiplicative.toAdd a t = p
  generalize Multiplicative.toAdd b t = q
  revert p q; decide

theorem flipB_mem {k : ℕ} (b : Fin k → ZMod 2) : flipB b ∈ treeAut k := by
  intro i x y
  unfold AgreeUpTo
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [flipB_apply, flipB_apply]
  generalize decide (b t = 1) = c
  revert c; cases x t <;> cases y t <;> decide

end SymCircMM.Dev.P211

namespace SymCircMM

open SymCircMM.Dev.P211 in
theorem chk_proposition_2_11_abelian_transitive_subgroups (k : ℕ) :
    ∃ H₁ H₂ : Subgroup (Equiv.Perm (Leaf k)), H₁ ≤ treeAut k ∧ H₂ ≤ treeAut k ∧
      IsCyclic H₁ ∧ Nat.card H₁ = 2 ^ k ∧ Nonempty (H₂ ≃* Multiplicative (Fin k → ZMod 2)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₁, a * b = b * a) ∧ (∀ a ∈ H₂, ∀ b ∈ H₂, a * b = b * a) ∧
      (∀ i j : Leaf k, ∃ g ∈ H₁, g i = j) ∧ (∀ i j : Leaf k, ∃ g ∈ H₂, g i = j) := by
  have hc : ∀ a ∈ (φ k).range, ∀ b ∈ (φ k).range, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hc2 : ∀ a ∈ (ψ k).range, ∀ b ∈ (ψ k).range, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have e1 := MonoidHom.ofInjective (φ_inj k)
  refine ⟨(φ k).range, (ψ k).range, ?_, ?_, ?_, ?_, ⟨(MonoidHom.ofInjective (ψ_inj k)).symm⟩,
    hc, hc2, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact tr_mem _
  · rintro _ ⟨a, rfl⟩; exact flipB_mem _
  · have : IsCyclic (Multiplicative (Fin (2 ^ k))) :=
      (MulEquiv.isCyclic (AddEquiv.toMultiplicative (ZMod.finEquiv (2 ^ k)).toAddEquiv)).mpr
        inferInstance
    exact isCyclic_of_surjective e1.toMonoidHom e1.surjective
  · rw [Nat.card_congr e1.toEquiv.symm]
    simp
  · intro i j
    refine ⟨φ k (Multiplicative.ofAdd (eqv k j - eqv k i)), ⟨_, rfl⟩, ?_⟩
    simp [φ, tr_apply]
  · intro i j
    refine ⟨flipB (fun t => if i t = j t then 0 else 1), ⟨Multiplicative.ofAdd _, rfl⟩, ?_⟩
    funext t
    rw [flipB_apply]
    cases hi : i t <;> cases hj : j t <;> simp [hi, hj]

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_proposition_2_11_abelian_transitive_subgroups := @SymCircMM.chk_proposition_2_11_abelian_transitive_subgroups
