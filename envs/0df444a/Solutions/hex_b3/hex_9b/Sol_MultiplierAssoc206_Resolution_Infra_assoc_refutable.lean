-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.Infra.assoc_refutable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:23.759136+00:00
-- url     : https://prove2.me/submissions/2c347f8b-2116-4ef3-94cb-19d285746f82

import Mathlib
import Definitions.hex_b6.hex_39.Def_MultiplierAssoc206_Resolution_Assoc
import Theorems.hex_81.hex_b5.Thm_MultiplierAssoc206_Resolution_Infra_implicational_completeness
open MultiplierAssoc206.Resolution
open Classical
namespace COMPAssoc
theorem sat_rename {α β : Type} (f : α → β) (Φ : CNF α) (a : β → Bool)
    (h : CNFSat a (Φ.rename f)) : CNFSat (a ∘ f) Φ := by
  intro C hC
  have hm : C.image (fun l => (f l.1, l.2)) ∈ Φ.rename f := Finset.mem_image.2 ⟨C, hC, rfl⟩
  obtain ⟨l', hl', hs⟩ := h _ hm
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
  exact ⟨l, hl, hs⟩
def ind {α β : Type} (a : β → Bool) (σ : Substitution α β) : α → Bool := fun v =>
  match σ v with
  | Sum.inl c => c
  | Sum.inr m => decide (a m.1 = m.2)
theorem lit_inr {α β : Type} (a : β → Bool) (σ : Substitution α β) (l : Literal α)
    (m : Literal β) (h : l.subst σ = Sum.inr m) : LitSat (ind a σ) l ↔ LitSat a m := by
  unfold Literal.subst at h
  unfold LitSat ind
  rcases hs : σ l.1 with c | m0
  · rw [hs] at h; simp at h
  · rw [hs] at h
    simp only [Sum.inr.injEq] at h
    subst h
    simp only
    cases hl : l.2 <;> cases hm : m0.2 <;> cases ha : a m0.1 <;> simp
theorem lit_inl {α β : Type} (a : β → Bool) (σ : Substitution α β) (l : Literal α)
    (h : l.subst σ = Sum.inl true) : LitSat (ind a σ) l := by
  unfold Literal.subst at h
  unfold LitSat ind
  rcases hs : σ l.1 with c | m0
  · rw [hs] at h; simp only [Sum.inl.injEq, decide_eq_true_eq] at h
    simp only; exact h
  · rw [hs] at h; simp at h
theorem mem_substLits {α β : Type} (σ : Substitution α β) (C : Clause α) (m : Literal β)
    (h : m ∈ C.substLits σ) : ∃ l ∈ C, l.subst σ = Sum.inr m := by
  unfold Clause.substLits at h
  obtain ⟨l, hl, hm⟩ := Finset.mem_biUnion.1 h
  refine ⟨l, hl, ?_⟩
  revert hm
  rcases l.subst σ with c | m'
  · simp
  · simp only [Finset.mem_singleton]; rintro rfl; rfl
theorem sat_subst {α β : Type} (σ : Substitution α β) (Φ : CNF α) (a : β → Bool)
    (h : CNFSat a (Φ.subst σ)) : CNFSat (ind a σ) Φ := by
  intro C hC
  by_cases ht : C.TriviallyTrue σ
  · rcases ht with ⟨l, hl, hs⟩ | ⟨y, h1, h2⟩
    · exact ⟨l, hl, lit_inl a σ l hs⟩
    · cases hy : a y
      · obtain ⟨l, hl, hs⟩ := mem_substLits σ C _ h2
        exact ⟨l, hl, (lit_inr a σ l _ hs).2 hy⟩
      · obtain ⟨l, hl, hs⟩ := mem_substLits σ C _ h1
        exact ⟨l, hl, (lit_inr a σ l _ hs).2 hy⟩
  · have hm : C.substLits σ ∈ Φ.subst σ :=
      Finset.mem_image.2 ⟨C, Finset.mem_filter.2 ⟨hC, ht⟩, rfl⟩
    obtain ⟨m, hm', hs⟩ := h _ hm
    obtain ⟨l, hl, hl'⟩ := mem_substLits σ C m hm'
    exact ⟨l, hl, (lit_inr a σ l m hl').2 hs⟩
theorem bitsVal_testBit (N : ℕ) : ∀ m : ℕ, bitsVal (fun i : Fin m => N.testBit i) = N % 2 ^ m := by
  intro m
  induction m with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ m ih =>
    unfold bitsVal at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ m) with h | h <;> simp [h]
theorem bitsVal_lt : ∀ (m : ℕ) (x : Fin m → Bool), bitsVal x < 2 ^ m := by
  intro m
  induction m with
  | zero => intro x; simp [bitsVal]
  | succ m ih =>
    intro x
    unfold bitsVal at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => x i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
    rw [pow_succ]
    split_ifs <;> omega
theorem bitsVal_range {m : ℕ} (x : Fin m → Bool) :
    bitsVal x = ∑ i ∈ Finset.range m, (if h : i < m then (if x ⟨i, h⟩ then 2 ^ i else 0) else 0) := by
  unfold bitsVal
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]
theorem bitsVal_pad (n : ℕ) (z : Fin n → Bool) :
    bitsVal (fun k : Fin (2 * n) => if h : (k : ℕ) < n then z ⟨k, h⟩ else false) = bitsVal z := by
  rw [bitsVal_range, bitsVal_range]
  have hsub : Finset.range n ⊆ Finset.range (2 * n) := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi, show i < 2 * n by omega]
  · intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    simp [hi']
theorem outer_out {m : ℕ} (M : MulEncoding m) (hM : M.IsExact) {β : Type}
    (σ : Substitution (MulVar M.W m) β) (a : β → Bool) (h : CNFSat (ind a σ) M.cnf)
    (X Y : Fin m → Bool) (hX : ∀ k, ind a σ (.x k) = X k) (hY : ∀ k, ind a σ (.y k) = Y k)
    (k : Fin (2 * m)) : ind a σ (.wire (M.out k)) = Nat.testBit (bitsVal X * bitsVal Y) k := by
  rw [(hM.1 _).1 h (M.out k)]
  have e1 : (fun i => ind a σ (MulVar.x i)) = X := funext hX
  have e2 : (fun i => ind a σ (MulVar.y i)) = Y := funext hY
  rw [e1, e2]; exact hM.2 X Y k
theorem assoc_unsat (Mul : (n : ℕ) → MulEncoding n) (hMul : ∀ n, (Mul n).IsExact) (n : ℕ) :
    Unsatisfiable (Assoc Mul n) := by
  intro a ha
  have hsub : ∀ C, (C ∈ innerXY Mul n ∨ C ∈ innerYZ Mul n ∨ C ∈ outerXYZ Mul n ∨
      C ∈ outerXYZ' Mul n ∨ C ∈ (Finset.univ.biUnion fun i => miterClauses Mul n i) ∨
      C = longMiterClause Mul n) → ClauseSat a C := by
    intro C hC
    apply ha
    simp only [Assoc, Finset.mem_union, Finset.mem_singleton]
    tauto
  set x : Fin n → Bool := fun i => a (.x i) with hx
  set y : Fin n → Bool := fun i => a (.y i) with hy
  set z : Fin n → Bool := fun i => a (.z i) with hz
  have hXY := sat_rename _ _ a (fun C hC => hsub C (Or.inl hC))
  have hXYw := ((hMul n).1 _).1 hXY
  have hXYout : ∀ k : Fin (2 * n), a (.xy ((Mul n).out k)) =
      Nat.testBit (bitsVal x * bitsVal y) k := by
    intro k
    have := hXYw ((Mul n).out k)
    simp only [Function.comp] at this
    rw [this]; exact (hMul n).2 x y k
  have hYZ := sat_rename _ _ a (fun C hC => hsub C (Or.inr (Or.inl hC)))
  have hYZw := ((hMul n).1 _).1 hYZ
  have hYZout : ∀ k : Fin (2 * n), a (.yz ((Mul n).out k)) =
      Nat.testBit (bitsVal y * bitsVal z) k := by
    intro k
    have := hYZw ((Mul n).out k)
    simp only [Function.comp] at this
    rw [this]; exact (hMul n).2 y z k
  have hP1 : bitsVal x * bitsVal y < 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' (bitsVal_lt n x) (bitsVal_lt n y)
  have hP2 : bitsVal y * bitsVal z < 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' (bitsVal_lt n y) (bitsVal_lt n z)
  have hO1 : CNFSat _ (Mul (2 * n)).cnf :=
    sat_subst _ _ a (fun C hC => hsub C (Or.inr (Or.inr (Or.inl hC))))
  have hO1w := ((hMul (2 * n)).1 _).1 hO1
  have hO2 : CNFSat _ (Mul (2 * n)).cnf :=
    sat_subst _ _ a (fun C hC => hsub C (Or.inr (Or.inr (Or.inr (Or.inl hC)))))
  have hO2w := ((hMul (2 * n)).1 _).1 hO2
  have hval : ∀ i : Fin (4 * n),
      a (outXYZ Mul n i) = a (outXYZ' Mul n i) := by
    intro i
    have e1 := outer_out _ (hMul (2 * n)) _ a hO1
      (fun k => Nat.testBit (bitsVal x * bitsVal y) k)
      (fun k => if h : (k : ℕ) < n then z ⟨k, h⟩ else false)
      (by intro k; dsimp only [ind]; rw [hXYout k]; simp)
      (by intro k; dsimp only [ind]; unfold padInput; split_ifs <;> simp [hz])
      ⟨i, by have := i.2; omega⟩
    have e2 := outer_out _ (hMul (2 * n)) _ a hO2
      (fun k => if h : (k : ℕ) < n then x ⟨k, h⟩ else false)
      (fun k => Nat.testBit (bitsVal y * bitsVal z) k)
      (by intro k; dsimp only [ind]; unfold padInput; split_ifs <;> simp [hx])
      (by intro k; dsimp only [ind]; rw [hYZout k]; simp)
      ⟨i, by have := i.2; omega⟩
    dsimp only [ind] at e1 e2
    rw [Bool.decide_eq_true] at e1 e2
    unfold outXYZ outXYZ'
    rw [e1, e2, bitsVal_pad, bitsVal_pad, bitsVal_testBit, bitsVal_testBit,
      Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt hP2, mul_assoc]
  obtain ⟨l, hl, hls⟩ := hsub _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
  simp only [LitSat] at hls
  have hm : ∀ C ∈ miterClauses Mul n i, ClauseSat a C := fun C hC =>
    hsub C (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hC⟩))))))
  have h1 := hm {(AssocVar.e i, false), (outXYZ Mul n i, true), (outXYZ' Mul n i, true)}
    (by simp [miterClauses])
  have h2 := hm {(AssocVar.e i, false), (outXYZ Mul n i, false), (outXYZ' Mul n i, false)}
    (by simp [miterClauses])
  have hv := hval i
  simp only [ClauseSat, LitSat, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left] at h1 h2
  rw [hls] at h1 h2
  cases hA : a (outXYZ Mul n i) <;> rw [hA] at hv h1 h2 <;> rw [← hv] at h1 h2 <;> simp at h1 h2
end COMPAssoc
open COMPAssoc in
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : ∀ n, (Mul n).IsExact)
    (n : ℕ) : ∃ π : List (Clause (AVar Mul n)), IsRefutation (Assoc Mul n) π := by
  obtain ⟨π, h1, ⟨C', hC', h2⟩, -⟩ :=
    MultiplierAssoc206.Resolution.Infra.implicational_completeness (Assoc Mul n) ∅
      (by rintro ⟨y, h, -⟩; simp at h) (fun a ha => absurd ha (assoc_unsat Mul hMul n a))
  have : C' = ∅ := Finset.subset_empty.1 hC'
  subst this
  exact ⟨π, h1, h2⟩
