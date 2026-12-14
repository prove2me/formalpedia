-- Prove2me | solution 1 for AHU.ArithLB.theorem_12_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:27:24.254356+00:00
-- url     : https://prove2.me/submissions/ed8b0918-2d79-44d9-a4a5-1411a56bc191

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst
import Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec
import Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount
import Theorems.hex_a1.hex_e1.Thm_AHU_ArithLB_theorem_12_2

open MvPolynomial AHU.ArithLB

/-! ### Part 1: Polynomials without `x` and affine-in-`x` polynomials -/

private lemma support_rename_inl_inr_zero {F : Type*} [CommRing F] {n p : ℕ}
    (h : MvPolynomial (Fin n) F) :
    ∀ m ∈ (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) h).support, ∀ j : Fin p, m (Sum.inr j) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    intro m hm j
    rw [rename_C, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    have hm0 : m = 0 := by
      by_contra hne
      simp at hm
      exact hne hm.1.symm
    simp [hm0]
  | add f₁ f₂ ih₁ ih₂ =>
    intro m hm j
    rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact ih₁ m h1 j
    · exact ih₂ m h2 j
  | mul_X f i ih =>
    intro m hm j
    rw [map_mul, rename_X] at hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm₂
    have hm₂' : m₂ = Finsupp.single (Sum.inl i) 1 := by
      by_contra hne
      simp [Ne.symm hne] at hm₂
    subst hm₂'
    simp [ih m₁ hm₁ j]

private lemma not_involvesSome_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (h : MvPolynomial (Fin n) F) :
    ¬ InvolvesSome (Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)) (rename Sum.inl h) := by
  rintro ⟨x, ⟨j, rfl⟩, m, hm, hne⟩
  exact hne (support_rename_inl_inr_zero h m hm j)

private lemma not_involvesSome_iff_exists_rename {F : Type*} [CommRing F] {n p : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin p) F) :
    ¬ InvolvesSome (Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)) f ↔
      ∃ h : MvPolynomial (Fin n) F, f = rename Sum.inl h := by
  constructor
  · intro hf
    let g : MvPolynomial (Fin n) F :=
      MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
        (fun _ : Fin p => (0 : MvPolynomial (Fin n) F))) f
    refine ⟨g, ?_⟩
    have hzero : ∀ m ∈ f.support, ∀ j : Fin p, m (Sum.inr j) = 0 := by
      intro m hm j
      by_contra hne
      exact hf ⟨Sum.inr j, ⟨j, rfl⟩, m, hm, hne⟩
    conv_lhs => rw [MvPolynomial.as_sum f]
    dsimp only [g]
    conv_rhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, rename_C,
      MvPolynomial.monomial_eq]
    congr 1
    simp only [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl ?_
    intro v hv
    rw [map_pow]
    cases v with
    | inl i => simp
    | inr j =>
      exfalso
      exact (Finsupp.mem_support_iff.mp hv) (hzero m hm j)
  · rintro ⟨h, rfl⟩
    exact not_involvesSome_rename_inl h

private def IsAffineInX {F : Type*} [CommRing F] {n p : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin p) F) : Prop :=
  ∃ (h : MvPolynomial (Fin n) F) (c : Fin p → F),
    f = rename Sum.inl h + ∑ j : Fin p, C (c j) * X (Sum.inr j)

private lemma isAffineInX_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (h : MvPolynomial (Fin n) F) :
    IsAffineInX (p := p) (rename Sum.inl h) := by
  refine ⟨h, 0, ?_⟩; simp

private lemma isAffineInX_C {F : Type*} [CommRing F] {n p : ℕ} (c : F) :
    IsAffineInX (n := n) (p := p) (C c : MvPolynomial (Fin n ⊕ Fin p) F) := by
  refine ⟨C c, 0, ?_⟩; simp

private lemma isAffineInX_X_inl {F : Type*} [CommRing F] {n p : ℕ} (i : Fin n) :
    IsAffineInX (n := n) (p := p) (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) := by
  refine ⟨X i, 0, ?_⟩; simp

private lemma isAffineInX_X_inr {F : Type*} [CommRing F] {n p : ℕ} (j₀ : Fin p) :
    IsAffineInX (n := n) (p := p) (X (Sum.inr j₀) : MvPolynomial (Fin n ⊕ Fin p) F) := by
  classical
  refine ⟨0, fun j => if j = j₀ then 1 else 0, ?_⟩; simp

private lemma isAffineInX_add {F : Type*} [CommRing F] {n p : ℕ}
    {f₁ f₂ : MvPolynomial (Fin n ⊕ Fin p) F} (h₁ : IsAffineInX f₁) (h₂ : IsAffineInX f₂) :
    IsAffineInX (f₁ + f₂) := by
  rcases h₁ with ⟨g₁, c₁, rfl⟩
  rcases h₂ with ⟨g₂, c₂, rfl⟩
  refine ⟨g₁ + g₂, fun j => c₁ j + c₂ j, ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]; ring

private lemma isAffineInX_sub {F : Type*} [CommRing F] {n p : ℕ}
    {f₁ f₂ : MvPolynomial (Fin n ⊕ Fin p) F} (h₁ : IsAffineInX f₁) (h₂ : IsAffineInX f₂) :
    IsAffineInX (f₁ - f₂) := by
  rcases h₁ with ⟨g₁, c₁, rfl⟩
  rcases h₂ with ⟨g₂, c₂, rfl⟩
  refine ⟨g₁ - g₂, fun j => c₁ j - c₂ j, ?_⟩
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring

private lemma isAffineInX_C_mul {F : Type*} [CommRing F] {n p : ℕ}
    (a : F) {f : MvPolynomial (Fin n ⊕ Fin p) F} (hf : IsAffineInX f) :
    IsAffineInX (C a * f) := by
  rcases hf with ⟨g, c, rfl⟩
  refine ⟨C a * g, fun j => a * c j, ?_⟩
  simp only [mul_add, map_mul, rename_C, Finset.mul_sum, mul_assoc]

/-! ### Part 2: Computation `snoc` and prefix helpers -/

private lemma prefixValues_eq_of_le {σ F : Type*} [CommRing F] (P : Computation σ F) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ P.length) (h₂ : k₂ ≤ P.length) (hle : k₁ ≤ k₂) (t : Fin k₁),
      P.prefixValues k₁ h₁ t = P.prefixValues k₂ h₂ ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ := by
  intro k₁ k₂ h₁ h₂ hle
  induction k₂ with
  | zero =>
    intro t
    have : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst this; exact Fin.elim0 t
  | succ k₂ ih =>
    intro t
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ k₂ := Nat.le_of_lt_succ hlt
      have hcast : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ : Fin (k₂ + 1)) =
          Fin.castSucc ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle'⟩ := rfl
      rw [hcast, Computation.prefixValues, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le h₂) hle' t

private lemma prefixValues_last {σ F : Type*} [CommRing F] (P : Computation σ F)
    (k : ℕ) (hk : k < P.length) :
    P.value ⟨k, hk⟩ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by
  have h1 := prefixValues_eq_of_le P (Nat.succ_le_of_lt hk) le_rfl (Nat.succ_le_of_lt hk)
    (Fin.last k)
  calc P.value ⟨k, hk⟩
      = P.prefixValues (k + 1) (Nat.succ_le_of_lt hk) (Fin.last k) := h1.symm
    _ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by simp [Computation.prefixValues]

private def compSnoc {σ F : Type*} (Q : Computation σ F) (s : Step σ F Q.length) :
    Computation σ F where
  length := Q.length + 1
  step k := Fin.lastCases (motive := fun k : Fin (Q.length + 1) => Step σ F k.val)
    s (fun j => Q.step j) k

private lemma compSnoc_step_castSucc {σ F : Type*} (Q : Computation σ F)
    (s : Step σ F Q.length) (j : Fin Q.length) :
    (compSnoc Q s).step j.castSucc = Q.step j := by
  unfold compSnoc
  exact Fin.lastCases_castSucc (motive := fun k : Fin (Q.length + 1) => Step σ F k.val) j

private lemma compSnoc_step_last {σ F : Type*} (Q : Computation σ F)
    (s : Step σ F Q.length) :
    (compSnoc Q s).step (Fin.last Q.length) = s := by
  unfold compSnoc
  exact Fin.lastCases_last (motive := fun k : Fin (Q.length + 1) => Step σ F k.val)

private lemma compSnoc_prefixValues {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) :
    ∀ (k : ℕ) (hk : k ≤ Q.length),
      (compSnoc Q s).prefixValues k (Nat.le_succ_of_le hk) = Q.prefixValues k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hstep : (compSnoc Q s).step ⟨k, Nat.le_succ_of_le hk⟩ = Q.step ⟨k, hk⟩ :=
      compSnoc_step_castSucc Q s ⟨k, hk⟩
    ext t
    simp only [Computation.prefixValues, hstep, ih (Nat.le_of_succ_le hk)]

private lemma compSnoc_value_castSucc {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) (j : Fin Q.length) :
    (compSnoc Q s).value j.castSucc = Q.value j := by
  unfold Computation.value
  change (compSnoc Q s).prefixValues (Q.length + 1) le_rfl j.castSucc = Q.prefixValues Q.length le_rfl j
  simp only [Computation.prefixValues, Fin.snoc_castSucc]
  exact congrFun (compSnoc_prefixValues Q s Q.length le_rfl) j

private lemma compSnoc_value_last {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) :
    (compSnoc Q s).value (Fin.last Q.length) = s.value Q.value := by
  unfold Computation.value
  have hpref := compSnoc_prefixValues Q s Q.length le_rfl
  change (compSnoc Q s).prefixValues (Q.length + 1) le_rfl (Fin.last Q.length) =
    s.value (Q.prefixValues Q.length le_rfl)
  simp only [Computation.prefixValues, Fin.snoc_last, hpref]
  have hst : (compSnoc Q s).step ⟨Q.length, Nat.lt_succ_self _⟩ = s := compSnoc_step_last Q s
  rw [hst]

private lemma compSnoc_leftValue_castSucc {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) (j : Fin Q.length) :
    (compSnoc Q s).leftValue j.castSucc = Q.leftValue j := by
  unfold Computation.leftValue
  have hst : (compSnoc Q s).step j.castSucc = Q.step j := compSnoc_step_castSucc Q s j
  have hpref := compSnoc_prefixValues Q s j.val j.isLt.le
  change ((compSnoc Q s).step j.castSucc).left.value
    ((compSnoc Q s).prefixValues j.val (Nat.le_succ_of_le j.isLt.le)) =
    (Q.step j).left.value (Q.prefixValues j.val j.isLt.le)
  rw [hst, hpref]

private lemma compSnoc_rightValue_castSucc {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) (j : Fin Q.length) :
    (compSnoc Q s).rightValue j.castSucc = Q.rightValue j := by
  unfold Computation.rightValue
  have hst : (compSnoc Q s).step j.castSucc = Q.step j := compSnoc_step_castSucc Q s j
  have hpref := compSnoc_prefixValues Q s j.val j.isLt.le
  change ((compSnoc Q s).step j.castSucc).right.value
    ((compSnoc Q s).prefixValues j.val (Nat.le_succ_of_le j.isLt.le)) =
    (Q.step j).right.value (Q.prefixValues j.val j.isLt.le)
  rw [hst, hpref]

private lemma compSnoc_leftValue_last {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) :
    (compSnoc Q s).leftValue (Fin.last Q.length) = s.left.value Q.value := by
  unfold Computation.leftValue Computation.value
  have hst : (compSnoc Q s).step (Fin.last Q.length) = s := compSnoc_step_last Q s
  have hpref := compSnoc_prefixValues Q s Q.length le_rfl
  change ((compSnoc Q s).step (Fin.last Q.length)).left.value
    ((compSnoc Q s).prefixValues Q.length (Nat.le_succ _)) =
    s.left.value (Q.prefixValues Q.length le_rfl)
  rw [hst, hpref]

private lemma compSnoc_rightValue_last {σ F : Type*} [CommRing F]
    (Q : Computation σ F) (s : Step σ F Q.length) :
    (compSnoc Q s).rightValue (Fin.last Q.length) = s.right.value Q.value := by
  unfold Computation.rightValue Computation.value
  have hst : (compSnoc Q s).step (Fin.last Q.length) = s := compSnoc_step_last Q s
  have hpref := compSnoc_prefixValues Q s Q.length le_rfl
  change ((compSnoc Q s).step (Fin.last Q.length)).right.value
    ((compSnoc Q s).prefixValues Q.length (Nat.le_succ _)) =
    s.right.value (Q.prefixValues Q.length le_rfl)
  rw [hst, hpref]

private lemma compSnoc_isActiveMul_castSucc {σ F : Type*} [CommRing F]
    (S : Set σ) (Q : Computation σ F) (s : Step σ F Q.length) (j : Fin Q.length) :
    (compSnoc Q s).IsActiveMul S j.castSucc ↔ Q.IsActiveMul S j := by
  unfold Computation.IsActiveMul
  rw [compSnoc_step_castSucc, compSnoc_leftValue_castSucc, compSnoc_rightValue_castSucc]

private lemma compSnoc_activeMulCount {σ F : Type*} [CommRing F]
    (S : Set σ) (Q : Computation σ F) (s : Step σ F Q.length) :
    (compSnoc Q s).activeMulCount S =
      Q.activeMulCount S +
        (by classical exact if (compSnoc Q s).IsActiveMul S (Fin.last Q.length) then 1 else 0) := by
  classical
  unfold Computation.activeMulCount
  let p1 : Fin (Q.length + 1) → Prop := fun k => (compSnoc Q s).IsActiveMul S k
  change (Finset.univ.filter p1).card =
    (Finset.univ.filter (fun k : Fin Q.length => Q.IsActiveMul S k)).card +
      if p1 (Fin.last Q.length) then 1 else 0
  have h1 := Finset.card_filter p1 (Finset.univ : Finset (Fin (Q.length + 1)))
  rw [h1, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [p1, compSnoc_isActiveMul_castSucc]

private lemma activeMulCount_le_mulCount {σ F : Type*} [CommRing F]
    (S : Set σ) (P : Computation σ F) :
    P.activeMulCount S ≤ P.mulCount := by
  classical
  unfold Computation.activeMulCount Computation.mulCount
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.1

/-! ### Part 3: Zero-active-mul prefix and substitution construction -/

private lemma exists_comp_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (h : MvPolynomial (Fin n) F) :
    ∀ (Q : Computation (Fin n ⊕ Fin p) F),
      Q.activeMulCount (Set.range Sum.inr) = 0 →
      ∃ (Q' : Computation (Fin n ⊕ Fin p) F) (hlen : Q.length ≤ Q'.length)
        (idx : Fin Q'.length),
        Q'.activeMulCount (Set.range Sum.inr) = 0 ∧
        (∀ j : Fin Q.length, Q'.value ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩ = Q.value j) ∧
        Q'.value idx = rename Sum.inl h := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    intro Q hQ
    let s : Step (Fin n ⊕ Fin p) F Q.length := ⟨.add, .const c, .const 0⟩
    refine ⟨compSnoc Q s, Nat.le_succ _, Fin.last Q.length, ?_, ?_, ?_⟩
    · rw [compSnoc_activeMulCount, hQ]
      have hna : ¬ (compSnoc Q s).IsActiveMul (Set.range Sum.inr) (Fin.last Q.length) := by
        unfold Computation.IsActiveMul
        rw [compSnoc_step_last]; simp [s]
      simp [hna]
    · intro j; exact compSnoc_value_castSucc Q s j
    · rw [compSnoc_value_last]; simp [s, Step.value, Op.apply, Operand.value]
  | add f₁ f₂ ih₁ ih₂ =>
    intro Q hQ
    rcases ih₁ Q hQ with ⟨Q₁, hlen₁, idx₁, hact₁, hval₁, hv₁⟩
    rcases ih₂ Q₁ hact₁ with ⟨Q₂, hlen₂, idx₂, hact₂, hval₂, hv₂⟩
    let idx₁' : Fin Q₂.length := ⟨idx₁.val, Nat.lt_of_lt_of_le idx₁.isLt hlen₂⟩
    let s : Step (Fin n ⊕ Fin p) F Q₂.length := ⟨.add, .var idx₁', .var idx₂⟩
    refine ⟨compSnoc Q₂ s, Nat.le_succ_of_le (le_trans hlen₁ hlen₂), Fin.last Q₂.length, ?_, ?_, ?_⟩
    · rw [compSnoc_activeMulCount, hact₂]
      have hna : ¬ (compSnoc Q₂ s).IsActiveMul (Set.range Sum.inr) (Fin.last Q₂.length) := by
        unfold Computation.IsActiveMul
        rw [compSnoc_step_last]; simp [s]
      simp [hna]
    · intro j
      have h1 := compSnoc_value_castSucc Q₂ s ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_trans hlen₁ hlen₂)⟩
      have h2 := hval₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen₁⟩
      have h3 := hval₁ j
      exact h1.trans (h2.trans h3)
    · rw [compSnoc_value_last]
      simp only [s, Step.value, Op.apply, Operand.value, map_add]
      rw [hval₂ idx₁, hv₁, hv₂]
  | mul_X f i ih =>
    intro Q hQ
    rcases ih Q hQ with ⟨Q₁, hlen₁, idx₁, hact₁, hval₁, hv₁⟩
    let s : Step (Fin n ⊕ Fin p) F Q₁.length := ⟨.mul, .var idx₁, .input (Sum.inl i)⟩
    refine ⟨compSnoc Q₁ s, Nat.le_succ_of_le hlen₁, Fin.last Q₁.length, ?_, ?_, ?_⟩
    · rw [compSnoc_activeMulCount, hact₁]
      have hna : ¬ (compSnoc Q₁ s).IsActiveMul (Set.range Sum.inr) (Fin.last Q₁.length) := by
        rintro ⟨_, ⟨hL, _⟩ | ⟨hR, _⟩⟩
        · rw [compSnoc_leftValue_last] at hL
          simp only [s, Operand.value, hv₁] at hL
          exact not_involvesSome_rename_inl f hL
        · rw [compSnoc_rightValue_last] at hR
          simp only [s, Operand.value] at hR
          have : (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) = rename Sum.inl (X i) := by simp
          rw [this] at hR
          exact not_involvesSome_rename_inl (X i) hR
      simp [hna]
    · intro j
      have h1 := compSnoc_value_castSucc Q₁ s ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen₁⟩
      exact h1.trans (hval₁ j)
    · rw [compSnoc_value_last]
      simp [s, Step.value, Op.apply, Operand.value, hv₁, map_mul, rename_X]

private lemma exists_comp_affine_prefix {F : Type*} [CommRing F] {n p : ℕ}
    (g : MvPolynomial (Fin n) F) (b : Fin p → F) (s : Finset (Fin p)) :
    ∃ (Q : Computation (Fin n ⊕ Fin p) F) (idx : Fin Q.length),
      Q.activeMulCount (Set.range Sum.inr) = 0 ∧
      Q.value idx = rename Sum.inl g + ∑ j ∈ s, C (b j) * X (Sum.inr j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let Q0 : Computation (Fin n ⊕ Fin p) F := ⟨0, fun k => Fin.elim0 k⟩
    have hQ0 : Q0.activeMulCount (Set.range Sum.inr) = 0 := by
      simp [Computation.activeMulCount, Q0]
    rcases exists_comp_rename_inl g Q0 hQ0 with ⟨Q, _, idx, hact, _, hv⟩
    exact ⟨Q, idx, hact, by simpa using hv⟩
  | @insert j s hj ih =>
    rcases ih with ⟨Q, idx, hact, hv⟩
    let s1 : Step (Fin n ⊕ Fin p) F Q.length := ⟨.mul, .const (b j), .input (Sum.inr j)⟩
    let Q1 := compSnoc Q s1
    have hact1 : Q1.activeMulCount (Set.range Sum.inr) = 0 := by
      change (compSnoc Q s1).activeMulCount (Set.range Sum.inr) = 0
      rw [compSnoc_activeMulCount, hact]
      have hna : ¬ (compSnoc Q s1).IsActiveMul (Set.range Sum.inr) (Fin.last Q.length) := by
        rintro ⟨_, ⟨hL, _⟩ | ⟨_, hL⟩⟩
        · rw [compSnoc_leftValue_last] at hL
          simp only [s1, Operand.value] at hL
          have : (C (b j) : MvPolynomial (Fin n ⊕ Fin p) F) = rename Sum.inl (C (b j)) := by simp
          rw [this] at hL
          exact not_involvesSome_rename_inl (C (b j)) hL
        · rw [compSnoc_leftValue_last] at hL
          exact hL ⟨b j, rfl⟩
      simp [hna]
    let s2 : Step (Fin n ⊕ Fin p) F Q1.length := ⟨.add, .var idx.castSucc, .var (Fin.last Q.length)⟩
    let Q2 := compSnoc Q1 s2
    have hact2 : Q2.activeMulCount (Set.range Sum.inr) = 0 := by
      change (compSnoc Q1 s2).activeMulCount (Set.range Sum.inr) = 0
      rw [compSnoc_activeMulCount, hact1]
      have hna : ¬ (compSnoc Q1 s2).IsActiveMul (Set.range Sum.inr) (Fin.last Q1.length) := by
        unfold Computation.IsActiveMul
        rw [compSnoc_step_last]; simp [s2]
      simp [hna]
    refine ⟨Q2, Fin.last Q1.length, hact2, ?_⟩
    rw [compSnoc_value_last]
    simp only [s2, Step.value, Op.apply, Operand.value]
    rw [compSnoc_value_castSucc, compSnoc_value_last, hv, Finset.sum_insert hj]
    simp only [s1, Step.value, Op.apply, Operand.value]
    ring

private noncomputable def substAlgHom {F : Type*} [CommRing F] {n p : ℕ}
    (j₀ : Fin p) (g : MvPolynomial (Fin n) F) (b : Fin p → F) :
    MvPolynomial (Fin n ⊕ Fin p) F →ₐ[F] MvPolynomial (Fin n ⊕ Fin p) F :=
  MvPolynomial.aeval (Sum.elim (fun i => X (Sum.inl i)) (fun j =>
    if j = j₀ then rename Sum.inl g + ∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j')
    else X (Sum.inr j)))

private lemma substAlgHom_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (j₀ : Fin p) (g : MvPolynomial (Fin n) F) (b : Fin p → F) (h : MvPolynomial (Fin n) F) :
    substAlgHom j₀ g b (rename Sum.inl h) = rename Sum.inl h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [substAlgHom]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X f i ih => rw [map_mul, rename_X, map_mul, ih]; simp [substAlgHom]

private lemma substAlgHom_preserves_active {F : Type*} [CommRing F] {n p : ℕ}
    (j₀ : Fin p) (g : MvPolynomial (Fin n) F) (b : Fin p → F)
    (A B : MvPolynomial (Fin n ⊕ Fin p) F) :
    let S := Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)
    let φ := substAlgHom j₀ g b
    ((InvolvesSome S (φ A) ∧ ¬ IsConstPoly (φ B)) ∨
      (InvolvesSome S (φ B) ∧ ¬ IsConstPoly (φ A))) →
    ((InvolvesSome S A ∧ ¬ IsConstPoly B) ∨
      (InvolvesSome S B ∧ ¬ IsConstPoly A)) := by
  intro S φ h
  have h1 : ∀ f, InvolvesSome S (φ f) → InvolvesSome S f := by
    intro f hf
    by_contra hnf
    rcases (not_involvesSome_iff_exists_rename f).mp hnf with ⟨h', rfl⟩
    rw [substAlgHom_rename_inl] at hf
    exact not_involvesSome_rename_inl h' hf
  have h2 : ∀ f, ¬ IsConstPoly (φ f) → ¬ IsConstPoly f := by
    rintro f hnf ⟨c, rfl⟩
    apply hnf
    refine ⟨c, ?_⟩
    simp [φ, substAlgHom]
  rcases h with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact Or.inl ⟨h1 A hA, h2 B hB⟩
  · exact Or.inr ⟨h1 B hB, h2 A hA⟩

private def shiftOperand {F : Type*} {n p : ℕ} (off k len : ℕ) (hlen : len = off + k)
    (v_sub : Fin off) (j₀ : Fin p) :
    Operand (Fin n ⊕ Fin p) F k → Operand (Fin n ⊕ Fin p) F len
  | .input (Sum.inl i) => .input (Sum.inl i)
  | .input (Sum.inr j) => if j = j₀ then .var ⟨v_sub.val, by omega⟩ else .input (Sum.inr j)
  | .const c => .const c
  | .var t => .var ⟨off + t.val, by omega⟩

private def shiftStep {F : Type*} {n p : ℕ} (off k len : ℕ) (hlen : len = off + k)
    (v_sub : Fin off) (j₀ : Fin p) (s : Step (Fin n ⊕ Fin p) F k) :
    Step (Fin n ⊕ Fin p) F len :=
  ⟨s.op, shiftOperand off k len hlen v_sub j₀ s.left, shiftOperand off k len hlen v_sub j₀ s.right⟩

private lemma exists_subst_computation {F : Type*} [CommRing F] {n p : ℕ}
    (P : Computation (Fin n ⊕ Fin p) F)
    (j₀ : Fin p) (g : MvPolynomial (Fin n) F) (b : Fin p → F)
    (k₀ : Fin P.length) (hk₀_act : P.IsActiveMul (Set.range Sum.inr) k₀)
    (hk₀_zero : substAlgHom j₀ g b (P.leftValue k₀) = 0 ∨ substAlgHom j₀ g b (P.rightValue k₀) = 0) :
    ∃ P' : Computation (Fin n ⊕ Fin p) F,
      P'.activeMulCount (Set.range Sum.inr) + 1 ≤ P.activeMulCount (Set.range Sum.inr) ∧
      ∀ t : Fin P.length, ∃ t' : Fin P'.length, P'.value t' = substAlgHom j₀ g b (P.value t) := by
  classical
  let S := Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)
  let φ := substAlgHom j₀ g b
  rcases exists_comp_affine_prefix g b (Finset.univ.erase j₀) with ⟨Q_pre, v_sub, hQ_act, hQ_val⟩
  have hbuild : ∀ (k : ℕ) (hk : k ≤ P.length),
      ∃ (Q : Computation (Fin n ⊕ Fin p) F) (hlen : Q.length = Q_pre.length + k),
        (∀ t : Fin Q_pre.length, Q.value ⟨t.val, by omega⟩ = Q_pre.value t) ∧
        (∀ t : Fin k, Q.value ⟨Q_pre.length + t.val, by omega⟩ = φ (P.prefixValues k hk t)) ∧
        Q.activeMulCount S + (if k₀.val < k then 1 else 0) ≤
          (Finset.univ.filter (fun t : Fin P.length => t.val < k ∧ P.IsActiveMul S t)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Q_pre, by simp, fun t => rfl, fun t => Fin.elim0 t, ?_⟩
      simpa [S] using hQ_act
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨Q, hlen, hpre, hval, hact⟩
      let s := shiftStep Q_pre.length k Q.length hlen v_sub j₀ (P.step ⟨k, hk⟩)
      let Q' := compSnoc Q s
      have hlen' : Q'.length = Q_pre.length + (k + 1) := by
        show Q.length + 1 = Q_pre.length + (k + 1); omega
      have hshift_op : ∀ opnd : Operand (Fin n ⊕ Fin p) F k,
          (shiftOperand Q_pre.length k Q.length hlen v_sub j₀ opnd).value Q.value =
            φ (opnd.value (P.prefixValues k (Nat.le_of_succ_le hk))) := by
        intro opnd
        cases opnd with
        | input x =>
          cases x with
          | inl i => simp [shiftOperand, Operand.value, φ, substAlgHom]
          | inr j =>
            simp only [shiftOperand, Operand.value]
            by_cases hj : j = j₀
            · subst hj
              simp only [↓reduceIte, hpre v_sub, hQ_val, φ, substAlgHom,
                MvPolynomial.aeval_X, Sum.elim_inr]
            · simp [hj, φ, substAlgHom]
        | const c => simp [shiftOperand, Operand.value, φ, substAlgHom]
        | var t =>
          simp only [shiftOperand, Operand.value]
          exact hval t
      have hL : Q'.leftValue (Fin.last Q.length) = φ (P.leftValue ⟨k, hk⟩) := by
        rw [compSnoc_leftValue_last]
        exact hshift_op (P.step ⟨k, hk⟩).left
      have hR : Q'.rightValue (Fin.last Q.length) = φ (P.rightValue ⟨k, hk⟩) := by
        rw [compSnoc_rightValue_last]
        exact hshift_op (P.step ⟨k, hk⟩).right
      have hlast_val : Q'.value (Fin.last Q.length) = φ (P.value ⟨k, hk⟩) := by
        rw [compSnoc_value_last, prefixValues_last P k hk]
        simp only [s, shiftStep, Step.value]
        rw [hshift_op, hshift_op]
        cases (P.step ⟨k, hk⟩).op <;> simp [Op.apply]
      have hpre' : ∀ t : Fin Q_pre.length, Q'.value ⟨t.val, by omega⟩ = Q_pre.value t := by
        intro t
        have hcast : (⟨t.val, by omega⟩ : Fin Q'.length) =
            Fin.castSucc ⟨t.val, by omega⟩ := rfl
        rw [hcast, compSnoc_value_castSucc, hpre t]
      have hval' : ∀ t : Fin (k + 1),
          Q'.value ⟨Q_pre.length + t.val, by omega⟩ = φ (P.prefixValues (k + 1) hk t) := by
        intro t
        refine Fin.lastCases ?_ ?_ t
        · have hidx : (⟨Q_pre.length + (Fin.last k).val, by omega⟩ : Fin Q'.length) =
              Fin.last Q.length := Fin.ext (by simp [hlen])
          rw [hidx, hlast_val, prefixValues_last P k hk]
          simp [Computation.prefixValues]
        · intro j
          have hidx : (⟨Q_pre.length + j.castSucc.val, by omega⟩ : Fin Q'.length) =
              Fin.castSucc ⟨Q_pre.length + j.val, by omega⟩ := rfl
          rw [hidx, compSnoc_value_castSucc, hval j]
          simp [Computation.prefixValues]
      have hfilt_step : (Finset.univ.filter (fun t : Fin P.length => t.val < k + 1 ∧ P.IsActiveMul S t)).card =
          (Finset.univ.filter (fun t : Fin P.length => t.val < k ∧ P.IsActiveMul S t)).card +
            if P.IsActiveMul S ⟨k, hk⟩ then 1 else 0 := by
        have hdisj : Finset.univ.filter (fun t : Fin P.length => t.val < k + 1 ∧ P.IsActiveMul S t) =
            (Finset.univ.filter (fun t : Fin P.length => t.val < k ∧ P.IsActiveMul S t)) ∪
              if P.IsActiveMul S ⟨k, hk⟩ then {⟨k, hk⟩} else ∅ := by
          ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hka
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hta⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
              · exact Or.inl ⟨h1, hta⟩
              · exact Or.inr (Fin.ext (show t.val = (⟨k, hk⟩ : Fin P.length).val from h2))
            · rintro (⟨h1, hta⟩ | rfl)
              · exact ⟨Nat.lt_succ_of_lt h1, hta⟩
              · exact ⟨Nat.lt_succ_self k, hka⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hlt, hta⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
              · exact ⟨h1, hta⟩
              · exfalso
                have heq : t = ⟨k, hk⟩ := Fin.ext (show t.val = (⟨k, hk⟩ : Fin P.length).val from h2)
                exact hka (heq ▸ hta)
            · rintro ⟨h1, hta⟩
              exact ⟨Nat.lt_succ_of_lt h1, hta⟩
        rw [hdisj, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs
          · simp [Finset.disjoint_singleton_right]
          · simp
      have hQ'_act : Q'.activeMulCount S =
          Q.activeMulCount S + if Q'.IsActiveMul S (Fin.last Q.length) then 1 else 0 :=
        compSnoc_activeMulCount S Q s
      have hact_imp : Q'.IsActiveMul S (Fin.last Q.length) → P.IsActiveMul S ⟨k, hk⟩ := by
        unfold Computation.IsActiveMul
        have hst : Q'.step (Fin.last Q.length) = s := compSnoc_step_last Q s
        rw [hst, hL, hR]
        rintro ⟨hop, hLR⟩
        exact ⟨hop, substAlgHom_preserves_active j₀ g b _ _ hLR⟩
      have hact' : Q'.activeMulCount S + (if k₀.val < k + 1 then 1 else 0) ≤
          (Finset.univ.filter (fun t : Fin P.length => t.val < k + 1 ∧ P.IsActiveMul S t)).card := by
        rw [hQ'_act, hfilt_step]
        by_cases hk0 : k₀.val = k
        · have hk0_eq : k₀ = ⟨k, hk⟩ := Fin.ext hk0
          have hPact : P.IsActiveMul S ⟨k, hk⟩ := hk0_eq ▸ hk₀_act
          have hQna : ¬ Q'.IsActiveMul S (Fin.last Q.length) := by
            unfold Computation.IsActiveMul
            rw [hL, hR, ← hk0_eq]
            rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · rcases hk₀_zero with hz | hz
              · rw [hz] at h1
                rcases h1 with ⟨_, _, m, hm, _⟩
                simp at hm
              · rw [hz] at h2
                exact h2 ⟨0, by simp⟩
            · rcases hk₀_zero with hz | hz
              · rw [hz] at h2
                exact h2 ⟨0, by simp⟩
              · rw [hz] at h1
                rcases h1 with ⟨_, _, m, hm, _⟩
                simp at hm
          have hlt1 : ¬ (k₀.val < k) := by omega
          have hlt2 : k₀.val < k + 1 := by omega
          simp only [hQna, ↓reduceIte, hPact, hlt2]
          simp only [hlt1, ↓reduceIte] at hact
          omega
        · have hiff : (k₀.val < k + 1) ↔ (k₀.val < k) := by omega
          have hstep_le : (if Q'.IsActiveMul S (Fin.last Q.length) then 1 else 0) ≤
              (if P.IsActiveMul S ⟨k, hk⟩ then 1 else 0) := by
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 (hact_imp h1)
            · exact Nat.zero_le 1
            · exact le_rfl
          simp only [hiff]
          omega
      exact ⟨Q', hlen', hpre', hval', hact'⟩
  rcases hbuild P.length le_rfl with ⟨P', hlen, _, hval, hact⟩
  refine ⟨P', ?_, ?_⟩
  · have hklt : k₀.val < P.length := k₀.isLt
    simp only [hklt, ↓reduceIte] at hact
    have hfeq : Finset.univ.filter (fun t : Fin P.length => t.val < P.length ∧ P.IsActiveMul S t) =
        Finset.univ.filter (fun t : Fin P.length => P.IsActiveMul S t) := by
      ext t; simp
    rw [hfeq] at hact
    exact hact
  · intro t
    exact ⟨⟨Q_pre.length + t.val, by omega⟩, hval t⟩

private lemma prefix_isAffineInX_of_no_active {F : Type*} [CommRing F] {n p : ℕ}
    (P : Computation (Fin n ⊕ Fin p) F) :
    ∀ (k : ℕ) (hk : k ≤ P.length),
      (∀ t : Fin P.length, t.val < k → ¬ P.IsActiveMul (Set.range Sum.inr) t) →
      ∀ t : Fin k, IsAffineInX (P.prefixValues k hk t) := by
  intro k
  induction k with
  | zero => intro _ _ t; exact Fin.elim0 t
  | succ k ih =>
    intro hk hno t
    have hno' : ∀ t : Fin P.length, t.val < k → ¬ P.IsActiveMul (Set.range Sum.inr) t :=
      fun s hs => hno s (Nat.lt_succ_of_lt hs)
    have hopnd : ∀ opnd : Operand (Fin n ⊕ Fin p) F k,
        IsAffineInX (opnd.value (P.prefixValues k (Nat.le_of_succ_le hk))) := by
      intro opnd
      cases opnd with
      | input x =>
        cases x with
        | inl i => exact isAffineInX_X_inl i
        | inr j => exact isAffineInX_X_inr j
      | const c => exact isAffineInX_C c
      | var j => exact ih (Nat.le_of_succ_le hk) hno' j
    refine Fin.lastCases ?_ ?_ t
    · simp only [Computation.prefixValues, Fin.snoc_last]
      cases hop : (P.step ⟨k, hk⟩).op
      · simp only [Step.value, hop, Op.apply]
        exact isAffineInX_add (hopnd _) (hopnd _)
      · simp only [Step.value, hop, Op.apply]
        exact isAffineInX_sub (hopnd _) (hopnd _)
      · simp only [Step.value, hop, Op.apply]
        have hna := hno ⟨k, hk⟩ (Nat.lt_succ_self k)
        change IsAffineInX (P.leftValue ⟨k, hk⟩ * P.rightValue ⟨k, hk⟩)
        by_cases hL : InvolvesSome (Set.range Sum.inr) (P.leftValue ⟨k, hk⟩)
        · have hRc : IsConstPoly (P.rightValue ⟨k, hk⟩) := by
            by_contra hnc
            exact hna ⟨hop, Or.inl ⟨hL, hnc⟩⟩
          rcases hRc with ⟨c, hc⟩
          rw [hc, mul_comm]
          exact isAffineInX_C_mul c (hopnd _)
        · by_cases hR : InvolvesSome (Set.range Sum.inr) (P.rightValue ⟨k, hk⟩)
          · have hLc : IsConstPoly (P.leftValue ⟨k, hk⟩) := by
              by_contra hnc
              exact hna ⟨hop, Or.inr ⟨hR, hnc⟩⟩
            rcases hLc with ⟨c, hc⟩
            rw [hc]
            exact isAffineInX_C_mul c (hopnd _)
          · rcases (not_involvesSome_iff_exists_rename _).mp hL with ⟨g1, hg1⟩
            rcases (not_involvesSome_iff_exists_rename _).mp hR with ⟨g2, hg2⟩
            rw [hg1, hg2, ← map_mul]
            exact isAffineInX_rename_inl (g1 * g2)
    · intro j
      simp only [Computation.prefixValues, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le hk) hno' j

private lemma operand_isAffineInX_of_no_active {F : Type*} [CommRing F] {n p : ℕ}
    (P : Computation (Fin n ⊕ Fin p) F) (k : Fin P.length)
    (hno : ∀ t : Fin P.length, t.val < k.val → ¬ P.IsActiveMul (Set.range Sum.inr) t) :
    IsAffineInX (P.leftValue k) ∧ IsAffineInX (P.rightValue k) := by
  have hpref := prefix_isAffineInX_of_no_active P k.val k.isLt.le hno
  have hopnd : ∀ opnd : Operand (Fin n ⊕ Fin p) F k.val,
      IsAffineInX (opnd.value (P.prefixValues k.val k.isLt.le)) := by
    intro opnd
    cases opnd with
    | input x =>
      cases x with
      | inl i => exact isAffineInX_X_inl i
      | inr j => exact isAffineInX_X_inr j
    | const c => exact isAffineInX_C c
    | var j => exact hpref j
  exact ⟨hopnd _, hopnd _⟩

private lemma substAlgHom_matVecAdd {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F)
    (j₀ : Fin p) (g : MvPolynomial (Fin n) F) (b : Fin p → F) (i : Fin r) :
    let M' : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F) :=
      fun r' j => if j = j₀ then 0 else M r' j + C (b j) * M r' j₀
    let y' : Fin r → MvPolynomial (Fin n) F := fun r' => y r' + M r' j₀ * g
    substAlgHom j₀ g b (matVecAdd M y i) = matVecAdd M' y' i := by
  classical
  intro M' y'
  unfold matVecAdd matVec
  simp only [map_add, map_sum, map_mul, substAlgHom_rename_inl]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h1 : substAlgHom j₀ g b (X (Sum.inr j₀)) =
      rename Sum.inl g + ∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j') := by
    simp [substAlgHom]
  have hsum_ne : ∑ j ∈ Finset.univ.erase j₀,
        rename Sum.inl (M i j) * substAlgHom j₀ g b (X (Sum.inr j)) =
      ∑ j ∈ Finset.univ.erase j₀, rename Sum.inl (M i j) * X (Sum.inr j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [substAlgHom, hne]
  rw [h1, hsum_ne]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h3 : rename Sum.inl (M' i j₀) * X (Sum.inr j₀) = 0 := by simp [M']
  rw [h3, zero_add]
  have h4 : ∑ j ∈ Finset.univ.erase j₀, rename Sum.inl (M' i j) * X (Sum.inr j) =
      (∑ j ∈ Finset.univ.erase j₀, rename Sum.inl (M i j) * X (Sum.inr j)) +
        rename Sum.inl (M i j₀) * ∑ j ∈ Finset.univ.erase j₀, C (b j) * X (Sum.inr j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp only [M', hne, ↓reduceIte, map_add, map_mul, rename_C]
    ring
  rw [h4]
  simp only [y', map_add, map_mul]
  ring

/-! ### Part 4: Row-rank lower bound on active multiplications (base case `c = 1`) -/

private noncomputable def stripConst {τ F : Type*} [CommRing F] :
    MvPolynomial τ F →ₗ[F] MvPolynomial τ F where
  toFun f := f - C (constantCoeff f)
  map_add' f g := by simp [map_add]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, map_mul, constantCoeff_C, mul_sub]

private lemma stripConst_C {τ F : Type*} [CommRing F] (c : F) :
    stripConst (C c : MvPolynomial τ F) = 0 := by
  simp [stripConst]

private noncomputable def xCoeff {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) :
    MvPolynomial (Fin n ⊕ Fin p) F →ₗ[F] MvPolynomial (Fin n) F :=
  (MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
    (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))).toLinearMap.comp
    (MvPolynomial.pderiv (Sum.inr j)).toLinearMap

private lemma pderiv_rename_inl {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p)
    (g : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv (Sum.inr j) (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X f i ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_X]
    simp

private lemma aeval_elim_rename_inl {F : Type*} [CommRing F] {n p : ℕ}
    (g : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
      (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))
      (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = g := by
  rw [MvPolynomial.aeval_rename]
  have hcomp : Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
      (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)) ∘ Sum.inl = MvPolynomial.X := by
    funext i; rfl
  rw [hcomp, MvPolynomial.aeval_X_left]
  rfl

private lemma xCoeff_rename_inl {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p)
    (g : MvPolynomial (Fin n) F) :
    xCoeff (n := n) j (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = 0 := by
  simp [xCoeff, pderiv_rename_inl]

private lemma xCoeff_C {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) (c : F) :
    xCoeff (n := n) j (C c : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  simp [xCoeff]

private lemma xCoeff_X_inl {F : Type*} [CommRing F] {n p : ℕ} (j : Fin p) (i : Fin n) :
    xCoeff (n := n) j (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  simp [xCoeff, MvPolynomial.pderiv_X]

private lemma xCoeff_X_inr {F : Type*} [CommRing F] {n p : ℕ} (j j' : Fin p) :
    xCoeff (n := n) j (X (Sum.inr j') : MvPolynomial (Fin n ⊕ Fin p) F) =
      if j' = j then C (1 : F) else C (0 : F) := by
  simp only [xCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
    MvPolynomial.pderiv_X]
  by_cases h : j' = j
  · subst h; simp
  · have h' : (Sum.inr j' : Fin n ⊕ Fin p) ≠ Sum.inr j := by simpa using h
    simp [h, h']

private lemma xCoeff_matVecAdd {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F) (i : Fin r) (j : Fin p) :
    xCoeff j (matVecAdd M y i) = M i j := by
  unfold matVecAdd matVec
  rw [map_add, xCoeff_rename_inl, add_zero, map_sum]
  have hterm : ∀ j' : Fin p,
      xCoeff j (rename Sum.inl (M i j') * X (Sum.inr j')) = if j' = j then M i j else 0 := by
    intro j'
    change MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
        (fun _ : Fin p => (0 : MvPolynomial (Fin n) F)))
        (MvPolynomial.pderiv (Sum.inr j) (rename Sum.inl (M i j') * X (Sum.inr j'))) = _
    rw [Derivation.leibniz, pderiv_rename_inl, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_X, map_mul]
    by_cases h : j' = j
    · subst h
      rw [Pi.single_eq_same, map_one, mul_one]
      simp only [↓reduceIte]
      exact aeval_elim_rename_inl (M i j')
    · have h' : (Sum.inr j' : Fin n ⊕ Fin p) ≠ Sum.inr j := by simpa using h
      simp [h, h']
  simp [hterm]

private noncomputable def psiMap {F : Type*} [CommRing F] {n p : ℕ} :
    MvPolynomial (Fin n ⊕ Fin p) F →ₗ[F] (Fin p → MvPolynomial (Fin n) F) :=
  LinearMap.pi (fun j => stripConst.comp (xCoeff j))

private lemma psiMap_rename_inl {F : Type*} [CommRing F] {n p : ℕ} (g : MvPolynomial (Fin n) F) :
    psiMap (n := n) (p := p) (rename (Sum.inl : Fin n → Fin n ⊕ Fin p) g) = 0 := by
  ext j; simp [psiMap, xCoeff_rename_inl]

private lemma psiMap_C {F : Type*} [CommRing F] {n p : ℕ} (c : F) :
    psiMap (n := n) (p := p) (C c : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j; simp [psiMap, xCoeff_C]

private lemma psiMap_X_inl {F : Type*} [CommRing F] {n p : ℕ} (i : Fin n) :
    psiMap (n := n) (p := p) (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j; simp [psiMap, xCoeff_X_inl]

private lemma psiMap_X_inr {F : Type*} [CommRing F] {n p : ℕ} (j' : Fin p) :
    psiMap (n := n) (p := p) (X (Sum.inr j') : MvPolynomial (Fin n ⊕ Fin p) F) = 0 := by
  ext j
  simp only [psiMap, LinearMap.pi_apply, LinearMap.comp_apply, xCoeff_X_inr, Pi.zero_apply]
  split_ifs <;> simp [stripConst]

private lemma psiMap_matVecAdd {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F) (i : Fin r) :
    psiMap (matVecAdd M y i) = fun j => stripConst (M i j) := by
  ext j
  simp [psiMap, xCoeff_matVecAdd]

private lemma matVecAdd_eq_affine_imp_const {F : Type*} [CommRing F] {n r p : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F) (i : Fin r)
    (haff : IsAffineInX (matVecAdd M y i)) :
    ∀ j : Fin p, ∃ c : F, M i j = C c := by
  rcases haff with ⟨h, c, heq⟩
  intro j
  refine ⟨c j, ?_⟩
  have hx := congrArg (xCoeff j) heq
  rw [xCoeff_matVecAdd, map_add, xCoeff_rename_inl, zero_add, map_sum] at hx
  have hterm : ∀ j' : Fin p,
      xCoeff (n := n) j (C (c j') * X (Sum.inr j') : MvPolynomial (Fin n ⊕ Fin p) F) =
        if j' = j then C (c j) else 0 := by
    intro j'
    rw [← smul_eq_C_mul, map_smul, xCoeff_X_inr, smul_eq_C_mul]
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  simpa [hterm] using hx

private lemma row_indep_le_activeMulCount {F : Type*} [Field F] {n p r q : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F)
    (rows : Fin q → Fin r)
    (hrows : LinearIndependent F (fun i : Fin q => fun j : Fin p => stripConst (M (rows i) j)))
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVecAdd M y)) :
    q ≤ P.activeMulCount (Set.range Sum.inr) := by
  classical
  let S_x : Set (Fin n ⊕ Fin p) := Set.range Sum.inr
  let K : Finset (Fin P.length) := Finset.univ.filter (fun k : Fin P.length => P.IsActiveMul S_x k)
  let W : Submodule F (Fin p → MvPolynomial (Fin n) F) :=
    Submodule.span F (Set.range (fun k : K => psiMap (P.value k.1)))
  have hprefix : ∀ (k : ℕ) (hk : k ≤ P.length) (t : Fin k),
      psiMap (P.prefixValues k hk t) ∈ W := by
    intro k
    induction k with
    | zero => intro _ t; exact Fin.elim0 t
    | succ k ih =>
      intro hk t
      have hopnd : ∀ opnd : Operand (Fin n ⊕ Fin p) F k,
          psiMap (opnd.value (P.prefixValues k (Nat.le_of_succ_le hk))) ∈ W := by
        intro opnd
        cases opnd with
        | input x =>
          cases x with
          | inl i => simp [Operand.value, psiMap_X_inl]
          | inr j => simp [Operand.value, psiMap_X_inr]
        | const c => simp [Operand.value, psiMap_C]
        | var j => exact ih (Nat.le_of_succ_le hk) j
      refine Fin.lastCases ?_ ?_ t
      · simp only [Computation.prefixValues, Fin.snoc_last]
        have hstep_val : (P.step ⟨k, hk⟩).value (P.prefixValues k (Nat.le_of_succ_le hk)) =
            P.value ⟨k, hk⟩ := (prefixValues_last P k hk).symm
        cases hop : (P.step ⟨k, hk⟩).op
        · simp only [Step.value, hop, Op.apply, map_add]
          exact W.add_mem (hopnd _) (hopnd _)
        · simp only [Step.value, hop, Op.apply, map_sub]
          exact W.sub_mem (hopnd _) (hopnd _)
        · by_cases hact : P.IsActiveMul S_x ⟨k, hk⟩
          · rw [hstep_val]
            have hkK : (⟨k, hk⟩ : Fin P.length) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩
            exact Submodule.subset_span ⟨⟨⟨k, hk⟩, hkK⟩, rfl⟩
          · simp only [Step.value, hop, Op.apply]
            change psiMap (P.leftValue ⟨k, hk⟩ * P.rightValue ⟨k, hk⟩) ∈ W
            by_cases hL : InvolvesSome S_x (P.leftValue ⟨k, hk⟩)
            · have hRc : IsConstPoly (P.rightValue ⟨k, hk⟩) := by
                by_contra hnc
                exact hact ⟨hop, Or.inl ⟨hL, hnc⟩⟩
              rcases hRc with ⟨c, hc⟩
              rw [hc, mul_comm, ← smul_eq_C_mul, map_smul]
              exact W.smul_mem c (hopnd _)
            · by_cases hR : InvolvesSome S_x (P.rightValue ⟨k, hk⟩)
              · have hLc : IsConstPoly (P.leftValue ⟨k, hk⟩) := by
                  by_contra hnc
                  exact hact ⟨hop, Or.inr ⟨hR, hnc⟩⟩
                rcases hLc with ⟨c, hc⟩
                rw [hc, ← smul_eq_C_mul, map_smul]
                exact W.smul_mem c (hopnd _)
              · rcases (not_involvesSome_iff_exists_rename _).mp hL with ⟨g1, hg1⟩
                rcases (not_involvesSome_iff_exists_rename _).mp hR with ⟨g2, hg2⟩
                rw [hg1, hg2, ← map_mul, psiMap_rename_inl]
                exact W.zero_mem
      · intro j
        simp only [Computation.prefixValues, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hk) j
  have hrow_mem : ∀ i : Fin q, (fun j => stripConst (M (rows i) j)) ∈ W := by
    intro i
    rcases hP (rows i) with ⟨k, hk⟩
    rw [← psiMap_matVecAdd M y (rows i), ← hk]
    exact hprefix P.length le_rfl k
  let rowVec : Fin q → W := fun i => ⟨fun j => stripConst (M (rows i) j), hrow_mem i⟩
  have hrow_ind : LinearIndependent F rowVec := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    rw [Fintype.linearIndependent_iff] at hrows
    apply hrows u
    funext j
    have h0 : (∑ i : Fin q, u i • rowVec i).1 j = 0 := by rw [hu]; rfl
    simpa [rowVec, AddSubmonoidClass.coe_finsetSum] using h0
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hle1 : Fintype.card (Fin q) ≤ Module.finrank F W := hrow_ind.fintype_card_le_finrank
  have hle2 : Module.finrank F W ≤ K.card := by
    calc Module.finrank F W
        ≤ (Finset.image (fun k : K => psiMap (P.value k.1)) Finset.univ).card := by
          simpa [W, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
            finrank_span_le_card (R := F) (Set.range (fun k : K => psiMap (P.value k.1)))
      _ ≤ (Finset.univ : Finset K).card := Finset.card_image_le
      _ = K.card := by simp
  have hcardK : K.card = P.activeMulCount (Set.range Sum.inr) := rfl
  simp only [Fintype.card_fin] at hle1
  omega

/-! ### Part 5: Main induction on `c` for Theorem 12.3 -/

private lemma cols_injective_of_hS {F : Type*} [Field F] {n p r q c : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (rows : Fin q → Fin r) (cols : Fin c → Fin p) (hq : 1 ≤ q)
    (hS : ∀ (u : Fin q → F) (v : Fin c → F),
      (∃ f : F, ∑ i, ∑ j, C (u i) * M (rows i) (cols j) * C (v j) = C f) ↔ (u = 0 ∨ v = 0)) :
    Function.Injective cols := by
  classical
  intro l₁ l₂ hl
  by_contra hne
  let i₀ : Fin q := ⟨0, by omega⟩
  let u : Fin q → F := Pi.single i₀ 1
  let v : Fin c → F := fun l => (if l = l₁ then (1 : F) else 0) - (if l = l₂ then (1 : F) else 0)
  have hu : u ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [u] at this
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 l₁
    simp [v, hne] at this
  have hsum : ∑ i : Fin q, ∑ j : Fin c, C (u i) * M (rows i) (cols j) * C (v j) = C 0 := by
    have houter : ∀ i : Fin q,
        (∑ j : Fin c, C (u i) * M (rows i) (cols j) * C (v j)) =
          if i = i₀ then ∑ j : Fin c, M (rows i₀) (cols j) * C (v j) else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, u, Pi.single_eq_same, map_one, one_mul]
      · simp only [hi, ↓reduceIte, u, Pi.single_eq_of_ne hi, map_zero, zero_mul, Finset.sum_const_zero]
    simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hinner : ∑ j : Fin c, M (rows i₀) (cols j) * C (v j) =
        M (rows i₀) (cols l₁) - M (rows i₀) (cols l₂) := by
      simp only [v, map_sub, mul_sub, Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin c, M (rows i₀) (cols j) * C (if j = l₁ then (1 : F) else 0) =
          M (rows i₀) (cols l₁) := by
        simp
      have hs2 : ∑ j : Fin c, M (rows i₀) (cols j) * C (if j = l₂ then (1 : F) else 0) =
          M (rows i₀) (cols l₂) := by
        simp
      rw [hs1, hs2]
    rw [hinner, hl, sub_self, map_zero]
  rcases (hS u v).mp ⟨0, hsum⟩ with hu0 | hv0
  · exact hu hu0
  · exact hv hv0

private lemma theorem_12_3_strong {F : Type*} [Field F] {n p r q : ℕ} (hq : 1 ≤ q) :
    ∀ (c' : ℕ) (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
      (y : Fin r → MvPolynomial (Fin n) F)
      (rows : Fin q → Fin r) (cols : Fin (c' + 1) → Fin p)
      (_hS : ∀ (u : Fin q → F) (v : Fin (c' + 1) → F),
        (∃ f : F, ∑ i, ∑ j, C (u i) * M (rows i) (cols j) * C (v j) = C f) ↔ (u = 0 ∨ v = 0))
      (P : Computation (Fin n ⊕ Fin p) F) (_hP : P.Computes (matVecAdd M y)),
      q + c' ≤ P.activeMulCount (Set.range Sum.inr) := by
  classical
  intro c'
  induction c' with
  | zero =>
    intro M y rows cols hS P hP
    simp only [add_zero]
    apply row_indep_le_activeMulCount M y rows _ P hP
    rw [Fintype.linearIndependent_iff]
    intro u hu
    let v : Fin 1 → F := fun _ => 1
    have hv : v ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [v] at this
    have hconst : ∃ f : F, ∑ i : Fin q, ∑ j : Fin 1, C (u i) * M (rows i) (cols j) * C (v j) = C f := by
      have h0 : stripConst (∑ i : Fin q, C (u i) * M (rows i) (cols 0)) = 0 := by
        have hev := congrFun hu (cols 0)
        rw [map_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hev
        convert hev using 1
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← smul_eq_C_mul, map_smul]
      refine ⟨constantCoeff (∑ i : Fin q, C (u i) * M (rows i) (cols 0)), ?_⟩
      have hsum1 : ∑ i : Fin q, ∑ j : Fin 1, C (u i) * M (rows i) (cols j) * C (v j) =
          ∑ i : Fin q, C (u i) * M (rows i) (cols 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [v]
      rw [hsum1]
      exact sub_eq_zero.mp h0
    have hu0 := (hS u v).mp hconst |>.resolve_right hv
    intro i; exact congrFun hu0 i
  | succ c' ih =>
    intro M y rows cols hS P hP
    let S_x : Set (Fin n ⊕ Fin p) := Set.range Sum.inr
    have hcols_inj := cols_injective_of_hS M rows cols hq hS
    -- Step 1: P must have at least one active multiplication.
    have hex_act : ∃ k : Fin P.length, P.IsActiveMul S_x k := by
      by_contra hno
      push Not at hno
      have haff_all : ∀ k : Fin P.length, IsAffineInX (P.value k) :=
        prefix_isAffineInX_of_no_active P P.length le_rfl (fun t _ => hno t)
      have hMconst : ∀ (i : Fin r) (j : Fin p), ∃ c : F, M i j = C c := by
        intro i
        rcases hP i with ⟨k, hk⟩
        exact matVecAdd_eq_affine_imp_const M y i (hk ▸ haff_all k)
      let i₀ : Fin q := ⟨0, by omega⟩
      let l₀ : Fin (c' + 2) := 0
      let u : Fin q → F := Pi.single i₀ 1
      let v : Fin (c' + 2) → F := Pi.single l₀ 1
      have hu : u ≠ 0 := fun h0 => by have := congrFun h0 i₀; simp [u] at this
      have hv : v ≠ 0 := fun h0 => by have := congrFun h0 l₀; simp [v] at this
      rcases hMconst (rows i₀) (cols l₀) with ⟨cval, hcval⟩
      have hsum : ∑ i : Fin q, ∑ j : Fin (c' + 2), C (u i) * M (rows i) (cols j) * C (v j) = C cval := by
        have houter : ∀ i : Fin q,
            (∑ j : Fin (c' + 2), C (u i) * M (rows i) (cols j) * C (v j)) =
              if i = i₀ then M (rows i₀) (cols l₀) else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte, u, Pi.single_eq_same, map_one, one_mul]
            have hinner : ∀ j : Fin (c' + 2),
                M (rows i₀) (cols j) * C (v j) = if j = l₀ then M (rows i₀) (cols l₀) else 0 := by
              intro j
              by_cases hj : j = l₀
              · subst hj; simp [v]
              · simp [v, hj]
            simp [hinner]
          · simp [u, hi]
        simp [houter, hcval]
      rcases (hS u v).mp ⟨cval, hsum⟩ with hu0 | hv0
      · exact hu hu0
      · exact hv hv0
    -- Step 2: Take the first active multiplication k₀.
    have hex_nat : ∃ m : ℕ, ∃ hm : m < P.length, P.IsActiveMul S_x ⟨m, hm⟩ := by
      rcases hex_act with ⟨k, hk⟩; exact ⟨k.val, k.isLt, hk⟩
    let m₀ := Nat.find hex_nat
    rcases Nat.find_spec hex_nat with ⟨hm₀, hk₀_act⟩
    let k₀ : Fin P.length := ⟨m₀, hm₀⟩
    have hno_before : ∀ t : Fin P.length, t.val < k₀.val → ¬ P.IsActiveMul S_x t := by
      intro t ht hta
      exact Nat.find_min hex_nat ht ⟨t.isLt, hta⟩
    have ⟨haffL, haffR⟩ := operand_isAffineInX_of_no_active P k₀ hno_before
    have hex_op : ∃ (f : MvPolynomial (Fin n ⊕ Fin p) F),
        (f = P.leftValue k₀ ∨ f = P.rightValue k₀) ∧ IsAffineInX f ∧ InvolvesSome S_x f := by
      rcases hk₀_act.2 with ⟨hL, _⟩ | ⟨hR, _⟩
      · exact ⟨P.leftValue k₀, Or.inl rfl, haffL, hL⟩
      · exact ⟨P.rightValue k₀, Or.inr rfl, haffR, hR⟩
    rcases hex_op with ⟨f, hf_side, ⟨h_f, c_f, hf_eq⟩, hf_inv⟩
    -- Helper: given any j₀ with c_f j₀ ≠ 0, build P' with strictly fewer active muls.
    have hsubst_step : ∀ (j₀ : Fin p) (_hc_ne : c_f j₀ ≠ 0),
        let g : MvPolynomial (Fin n) F := - C (c_f j₀)⁻¹ * h_f
        let b : Fin p → F := fun j => - (c_f j₀)⁻¹ * c_f j
        let M' : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F) :=
          fun r' j => if j = j₀ then 0 else M r' j + C (b j) * M r' j₀
        let y' : Fin r → MvPolynomial (Fin n) F := fun r' => y r' + M r' j₀ * g
        ∃ P' : Computation (Fin n ⊕ Fin p) F,
          P'.activeMulCount S_x + 1 ≤ P.activeMulCount S_x ∧ P'.Computes (matVecAdd M' y') := by
      intro j₀ hc_ne g b M' y'
      have hf_zero : substAlgHom j₀ g b f = 0 := by
        rw [hf_eq]
        simp only [map_add, substAlgHom_rename_inl, map_sum, map_mul]
        have hC : ∀ c : F, substAlgHom j₀ g b (C c) = C c := fun c => by simp [substAlgHom]
        simp only [hC]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hsub_j0 : substAlgHom j₀ g b (X (Sum.inr j₀)) =
            rename Sum.inl g + ∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j') := by
          simp [substAlgHom]
        have hsum_ne : ∑ j ∈ Finset.univ.erase j₀, C (c_f j) * substAlgHom j₀ g b (X (Sum.inr j)) =
            ∑ j ∈ Finset.univ.erase j₀, C (c_f j) * X (Sum.inr j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [substAlgHom, hne]
        rw [hsub_j0, hsum_ne]
        have hg_term : (C (c_f j₀) : MvPolynomial (Fin n ⊕ Fin p) F) * rename Sum.inl g =
            - rename Sum.inl h_f := by
          simp only [g, map_mul, map_neg, rename_C]
          rw [← mul_assoc, mul_neg, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, neg_one_mul]
        have hsum_term : (C (c_f j₀) : MvPolynomial (Fin n ⊕ Fin p) F) *
              (∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j')) +
            ∑ j' ∈ Finset.univ.erase j₀, C (c_f j') * X (Sum.inr j') = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero ?_
          intro j' _
          simp only [b, ← mul_assoc, ← map_mul]
          have : c_f j₀ * -(c_f j₀)⁻¹ * c_f j' + c_f j' = 0 := by
            field_simp [hc_ne]; ring
          rw [← add_mul, ← map_add, this, map_zero, zero_mul]
        rw [mul_add, hg_term]
        calc rename Sum.inl h_f + (-rename Sum.inl h_f +
              C (c_f j₀) * ∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j') +
              ∑ j ∈ Finset.univ.erase j₀, C (c_f j) * X (Sum.inr j))
            = (rename Sum.inl h_f + -rename Sum.inl h_f) +
              (C (c_f j₀) * (∑ j' ∈ Finset.univ.erase j₀, C (b j') * X (Sum.inr j')) +
              ∑ j' ∈ Finset.univ.erase j₀, C (c_f j') * X (Sum.inr j')) := by ring
          _ = 0 := by rw [add_neg_cancel, hsum_term, add_zero]
      have hk₀_zero : substAlgHom j₀ g b (P.leftValue k₀) = 0 ∨
          substAlgHom j₀ g b (P.rightValue k₀) = 0 := by
        rcases hf_side with rfl | rfl
        · exact Or.inl hf_zero
        · exact Or.inr hf_zero
      rcases exists_subst_computation P j₀ g b k₀ hk₀_act hk₀_zero with ⟨P', hP'_act, hP'_val⟩
      refine ⟨P', hP'_act, ?_⟩
      intro i
      rcases hP i with ⟨t, ht⟩
      rcases hP'_val t with ⟨t', ht'⟩
      refine ⟨t', ?_⟩
      rw [ht', ht]
      exact substAlgHom_matVecAdd M y j₀ g b i
    -- Step 3: Split on whether some column of S has nonzero coefficient in c_f.
    by_cases hcol_nz : ∃ l₀ : Fin (c' + 2), c_f (cols l₀) ≠ 0
    · rcases hcol_nz with ⟨l₀, hc_ne⟩
      let j₀ : Fin p := cols l₀
      let g : MvPolynomial (Fin n) F := - C (c_f j₀)⁻¹ * h_f
      let b : Fin p → F := fun j => - (c_f j₀)⁻¹ * c_f j
      let M' : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F) :=
        fun r' j => if j = j₀ then 0 else M r' j + C (b j) * M r' j₀
      let y' : Fin r → MvPolynomial (Fin n) F := fun r' => y r' + M r' j₀ * g
      rcases hsubst_step j₀ hc_ne with ⟨P', hP'_act, hP'_comp⟩
      let cols' : Fin (c' + 1) → Fin p := fun k => cols (l₀.succAbove k)
      have hS' : ∀ (u : Fin q → F) (v' : Fin (c' + 1) → F),
          (∃ f : F, ∑ i, ∑ k, C (u i) * M' (rows i) (cols' k) * C (v' k) = C f) ↔ (u = 0 ∨ v' = 0) := by
        intro u v'
        let v : Fin (c' + 2) → F := l₀.insertNth (∑ k : Fin (c' + 1), b (cols' k) * v' k) v'
        have hv_eq : v = 0 ↔ v' = 0 := by
          constructor
          · intro hv0
            funext k
            have := congrFun hv0 (l₀.succAbove k)
            simpa [v] using this
          · intro hv'0
            funext l
            by_cases hl : l = l₀
            · subst hl; simp [v, hv'0]
            · rcases Fin.exists_succAbove_eq hl with ⟨k, rfl⟩
              simp [v, hv'0]
        have hsum_eq : ∑ i : Fin q, ∑ k : Fin (c' + 1), C (u i) * M' (rows i) (cols' k) * C (v' k) =
            ∑ i : Fin q, ∑ l : Fin (c' + 2), C (u i) * M (rows i) (cols l) * C (v l) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Fin.sum_univ_succAbove _ l₀]
          have hvl0 : (C (v l₀) : MvPolynomial (Fin n) F) =
              ∑ k : Fin (c' + 1), C (b (cols' k)) * C (v' k) := by
            simp only [v, Fin.insertNth_apply_same, map_sum, map_mul]
          have hterm_l0 : C (u i) * M (rows i) (cols l₀) * C (v l₀) =
              ∑ k : Fin (c' + 1), C (u i) * (C (b (cols' k)) * M (rows i) j₀) * C (v' k) := by
            rw [hvl0, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k _
            dsimp only [j₀]; ring
          have hterm_rest : ∑ k : Fin (c' + 1), C (u i) * M (rows i) (cols (l₀.succAbove k)) * C (v (l₀.succAbove k)) =
              ∑ k : Fin (c' + 1), C (u i) * M (rows i) (cols' k) * C (v' k) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            simp [v, cols']
          rw [hterm_l0, hterm_rest, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro k _
          have hne_col : cols' k ≠ j₀ := by
            intro heq
            exact Fin.succAbove_ne l₀ k (hcols_inj heq)
          simp only [M', hne_col, ↓reduceIte]
          ring
        rw [hsum_eq, hS u v, hv_eq]
      have hih := ih M' y' rows cols' hS' P' hP'_comp
      dsimp only [S_x] at hP'_act
      omega
    · push Not at hcol_nz
      have hex_j₀ : ∃ j₀ : Fin p, c_f j₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        have : f = rename Sum.inl h_f := by simp [hf_eq, h0]
        rw [this] at hf_inv
        exact not_involvesSome_rename_inl h_f hf_inv
      rcases hex_j₀ with ⟨j₀, hc_ne⟩
      let g : MvPolynomial (Fin n) F := - C (c_f j₀)⁻¹ * h_f
      let b : Fin p → F := fun j => - (c_f j₀)⁻¹ * c_f j
      let M' : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F) :=
        fun r' j => if j = j₀ then 0 else M r' j + C (b j) * M r' j₀
      let y' : Fin r → MvPolynomial (Fin n) F := fun r' => y r' + M r' j₀ * g
      rcases hsubst_step j₀ hc_ne with ⟨P', hP'_act, hP'_comp⟩
      let cols' : Fin (c' + 1) → Fin p := fun k => cols k.castSucc
      have hM'_unchanged : ∀ (i : Fin r) (k : Fin (c' + 1)), M' i (cols' k) = M i (cols' k) := by
        intro i k
        have hne : cols' k ≠ j₀ := by
          intro heq
          exact hc_ne (heq ▸ hcol_nz k.castSucc)
        have hb0 : b (cols' k) = 0 := by
          simp [b, cols', hcol_nz k.castSucc]
        simp [M', hne, hb0]
      have hS' : ∀ (u : Fin q → F) (v' : Fin (c' + 1) → F),
          (∃ f : F, ∑ i, ∑ k, C (u i) * M' (rows i) (cols' k) * C (v' k) = C f) ↔ (u = 0 ∨ v' = 0) := by
        intro u v'
        let v : Fin (c' + 2) → F := Fin.snoc v' 0
        have hv_eq : v = 0 ↔ v' = 0 := by
          constructor
          · intro hv0
            funext k
            have := congrFun hv0 k.castSucc
            simpa [v] using this
          · intro hv'0
            funext l
            refine Fin.lastCases ?_ ?_ l
            · simp [v]
            · intro k; simp [v, hv'0]
        have hsum_eq : ∑ i : Fin q, ∑ k : Fin (c' + 1), C (u i) * M' (rows i) (cols' k) * C (v' k) =
            ∑ i : Fin q, ∑ l : Fin (c' + 2), C (u i) * M (rows i) (cols l) * C (v l) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          conv_rhs => rw [Fin.sum_univ_castSucc]
          have hlast : C (u i) * M (rows i) (cols (Fin.last (c' + 1))) * C (v (Fin.last (c' + 1))) = 0 := by
            simp [v]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hM'_unchanged]
          simp [v, cols']
        rw [hsum_eq, hS u v, hv_eq]
      have hih := ih M' y' rows cols' hS' P' hP'_comp
      dsimp only [S_x] at hP'_act
      omega

theorem solution {F : Type*} [Field F] {n p r q c : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (rows : Fin q → Fin r) (cols : Fin c → Fin p) (hq : 1 ≤ q) (hc : 1 ≤ c)
    (hS : ∀ (u : Fin q → F) (v : Fin c → F),
      (∃ f : F, ∑ i, ∑ j, C (u i) * M (rows i) (cols j) * C (v j) = C f) ↔ (u = 0 ∨ v = 0))
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVec M)) :
    q + c - 1 ≤ P.mulCount := by
  classical
  by_cases hq1 : q = 1
  · -- When q = 1, the c columns of S are linearly independent modulo F^r, so Theorem 12.2 applies directly.
    subst hq1
    have hcols_inj := cols_injective_of_hS M rows cols le_rfl hS
    let Scols : Finset (Fin p) := Finset.univ.image cols
    have hScard : Scols.card = c := by
      rw [Finset.card_image_of_injective _ hcols_inj, Finset.card_fin]
    have hSind : LinIndepModConst (fun j : Scols => M.transpose j.1) := by
      intro w hw
      let u : Fin 1 → F := fun _ => 1
      have hu : u ≠ 0 := fun h0 => by have := congrFun h0 0; simp [u] at this
      let v : Fin c → F := fun l => w ⟨cols l, Finset.mem_image_of_mem cols (Finset.mem_univ l)⟩
      have hconst : ∃ f : F, ∑ i : Fin 1, ∑ l : Fin c, C (u i) * M (rows i) (cols l) * C (v l) = C f := by
        rcases hw (rows 0) with ⟨f, hf⟩
        refine ⟨f, ?_⟩
        rw [← hf]
        simp only [Fin.sum_univ_one, u, map_one, one_mul, Matrix.transpose_apply]
        refine Finset.sum_bij (fun (l : Fin c) _ =>
            (⟨cols l, Finset.mem_image_of_mem cols (Finset.mem_univ l)⟩ : Scols)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact hcols_inj (Subtype.mk.inj hab)
        · intro j _
          rcases Finset.mem_image.mp j.2 with ⟨l, _, hl⟩
          exact ⟨l, Finset.mem_univ _, Subtype.ext hl⟩
        · intro l _
          simp only [v]
          ring
      have hv0 := (hS u v).mp hconst |>.resolve_left hu
      intro j
      rcases Finset.mem_image.mp j.2 with ⟨l, _, hl⟩
      have hsub : j = ⟨cols l, Finset.mem_image_of_mem cols (Finset.mem_univ l)⟩ := Subtype.ext hl.symm
      rw [hsub]
      exact congrFun hv0 l
    have hcol_ge : c ≤ colRankModConst M := by
      unfold colRankModConst rowRankModConst
      apply le_csSup
      · refine ⟨p, ?_⟩
        rintro k ⟨s, rfl, _⟩
        simpa using s.card_le_univ
      · exact ⟨Scols, hScard, hSind⟩
    have hP0 : P.Computes (matVecAdd M 0) := by
      intro i
      rcases hP i with ⟨k, hk⟩
      exact ⟨k, by simpa [matVecAdd] using hk⟩
    have h12_2 := AHU.ArithLB.theorem_12_2 M 0 rfl (le_trans hc hcol_ge) P hP0
    have hle := activeMulCount_le_mulCount (Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)) P
    omega
  · -- General case: induction on c ≥ 1 using active multiplication elimination and row-rank base case.
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hP0 : P.Computes (matVecAdd M 0) := by
      intro i
      rcases hP i with ⟨k, hk⟩
      exact ⟨k, by simpa [matVecAdd] using hk⟩
    have hact := theorem_12_3_strong hq c' M 0 rows cols hS P hP0
    have hle := activeMulCount_le_mulCount (Set.range (Sum.inr : Fin p → Fin n ⊕ Fin p)) P
    omega
