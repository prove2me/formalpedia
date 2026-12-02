-- Prove2me | solution 1 for OneOfManyCC.Supplement.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:21:53.31573+00:00
-- url     : https://prove2.me/submissions/200c5565-0d50-4254-b57f-13b917aca25c

import Mathlib
import Definitions.hex_0f.hex_06.Def_OneOfManyCC_Supplement_DeMorgan
import Definitions.hex_2d.hex_d5.Def_OneOfManyCC_Supplement_Agr2

section
namespace OneOfManyCC.Supplement
namespace Dev.T15

theorem leafCount_pos {Λ : Type} : ∀ φ : Formula Λ, 1 ≤ leafCount φ
  | .leaf _ => le_refl _
  | .and a b => by have := leafCount_pos a; simp only [leafCount]; omega
  | .or a b => by have := leafCount_pos a; simp only [leafCount]; omega

theorem leafCount_le_pow {Λ : Type} : ∀ φ : Formula Λ, leafCount φ ≤ 2 ^ φ.depth
  | .leaf _ => by simp [leafCount, Formula.depth]
  | .and a b => by
    have h1 := leafCount_le_pow a
    have h2 := leafCount_le_pow b
    have h3 : 2 ^ a.depth ≤ 2 ^ (max a.depth b.depth) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ b.depth ≤ 2 ^ (max a.depth b.depth) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leafCount, Formula.depth, pow_succ]; omega
  | .or a b => by
    have h1 := leafCount_le_pow a
    have h2 := leafCount_le_pow b
    have h3 : 2 ^ a.depth ≤ 2 ^ (max a.depth b.depth) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 2 ^ b.depth ≤ 2 ^ (max a.depth b.depth) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leafCount, Formula.depth, pow_succ]; omega

theorem tree_and {ι : Type} (D B : ℕ) : ∀ (k : ℕ) (l : List (Formula (DMLeaf ι))), l ≠ [] →
    l.length ≤ 2 ^ k → (∀ ψ ∈ l, ψ.depth ≤ D) → (∀ ψ ∈ l, leafCount ψ ≤ B) →
    ∃ Φ : Formula (DMLeaf ι), (∀ x, Φ.eval dmVal x = true ↔ ∀ ψ ∈ l, ψ.eval dmVal x = true) ∧
      Φ.depth ≤ D + k ∧ leafCount Φ ≤ l.length * B := by
  intro k
  induction k with
  | zero =>
    intro l hne hlen hD hB
    rcases l with _ | ⟨ψ, _ | ⟨ψ', l'⟩⟩
    · exact absurd rfl hne
    · refine ⟨ψ, ?_, ?_, ?_⟩
      · intro x; simp
      · simpa using hD ψ (by simp)
      · simpa using hB ψ (by simp)
    · simp at hlen
  | succ k ih =>
    intro l hne hlen hD hB
    by_cases h1 : l.length ≤ 1
    · rcases l with _ | ⟨ψ, _ | ⟨ψ', l'⟩⟩
      · exact absurd rfl hne
      · refine ⟨ψ, ?_, ?_, ?_⟩
        · intro x; simp
        · have := hD ψ (by simp); omega
        · simpa using hB ψ (by simp)
      · simp at h1
    · have hm : 2 ≤ l.length := by omega
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hs1 : (l.take (l.length / 2)).length = l.length / 2 := by simp; omega
      have hs2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := by simp
      obtain ⟨Φ1, e1, d1, c1⟩ := ih (l.take (l.length / 2))
        (by intro h; rw [h] at hs1; simp at hs1; omega) (by omega)
        (fun ψ hψ => hD ψ (List.mem_of_mem_take hψ)) (fun ψ hψ => hB ψ (List.mem_of_mem_take hψ))
      obtain ⟨Φ2, e2, d2, c2⟩ := ih (l.drop (l.length / 2))
        (by intro h; rw [h] at hs2; simp at hs2; omega) (by omega)
        (fun ψ hψ => hD ψ (List.mem_of_mem_drop hψ)) (fun ψ hψ => hB ψ (List.mem_of_mem_drop hψ))
      refine ⟨Formula.and Φ1 Φ2, ?_, ?_, ?_⟩
      · intro x
        simp only [Formula.eval, Bool.and_eq_true, e1, e2]
        constructor
        · rintro ⟨a, b⟩ ψ hψ
          have : ψ ∈ l.take (l.length / 2) ++ l.drop (l.length / 2) := by
            rw [List.take_append_drop]; exact hψ
          rcases List.mem_append.1 this with h | h
          · exact a ψ h
          · exact b ψ h
        · intro h
          exact ⟨fun ψ hψ => h ψ (List.mem_of_mem_take hψ), fun ψ hψ => h ψ (List.mem_of_mem_drop hψ)⟩
      · simp only [Formula.depth]; omega
      · simp only [leafCount]
        rw [hs1] at c1; rw [hs2] at c2
        calc leafCount Φ1 + leafCount Φ2 ≤ l.length / 2 * B + (l.length - l.length / 2) * B := by omega
          _ = l.length * B := by rw [← Nat.add_mul]; congr 1; omega

theorem tree_or {ι : Type} (D B : ℕ) : ∀ (k : ℕ) (l : List (Formula (DMLeaf ι))), l ≠ [] →
    l.length ≤ 2 ^ k → (∀ ψ ∈ l, ψ.depth ≤ D) → (∀ ψ ∈ l, leafCount ψ ≤ B) →
    ∃ Φ : Formula (DMLeaf ι), (∀ x, Φ.eval dmVal x = true ↔ ∃ ψ ∈ l, ψ.eval dmVal x = true) ∧
      Φ.depth ≤ D + k ∧ leafCount Φ ≤ l.length * B := by
  intro k
  induction k with
  | zero =>
    intro l hne hlen hD hB
    rcases l with _ | ⟨ψ, _ | ⟨ψ', l'⟩⟩
    · exact absurd rfl hne
    · refine ⟨ψ, ?_, ?_, ?_⟩
      · intro x; simp
      · simpa using hD ψ (by simp)
      · simpa using hB ψ (by simp)
    · simp at hlen
  | succ k ih =>
    intro l hne hlen hD hB
    by_cases h1 : l.length ≤ 1
    · rcases l with _ | ⟨ψ, _ | ⟨ψ', l'⟩⟩
      · exact absurd rfl hne
      · refine ⟨ψ, ?_, ?_, ?_⟩
        · intro x; simp
        · have := hD ψ (by simp); omega
        · simpa using hB ψ (by simp)
      · simp at h1
    · have hm : 2 ≤ l.length := by omega
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hs1 : (l.take (l.length / 2)).length = l.length / 2 := by simp; omega
      have hs2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := by simp
      obtain ⟨Φ1, e1, d1, c1⟩ := ih (l.take (l.length / 2))
        (by intro h; rw [h] at hs1; simp at hs1; omega) (by omega)
        (fun ψ hψ => hD ψ (List.mem_of_mem_take hψ)) (fun ψ hψ => hB ψ (List.mem_of_mem_take hψ))
      obtain ⟨Φ2, e2, d2, c2⟩ := ih (l.drop (l.length / 2))
        (by intro h; rw [h] at hs2; simp at hs2; omega) (by omega)
        (fun ψ hψ => hD ψ (List.mem_of_mem_drop hψ)) (fun ψ hψ => hB ψ (List.mem_of_mem_drop hψ))
      refine ⟨Formula.or Φ1 Φ2, ?_, ?_, ?_⟩
      · intro x
        simp only [Formula.eval, Bool.or_eq_true, e1, e2]
        constructor
        · rintro (⟨ψ, hψ, a⟩ | ⟨ψ, hψ, a⟩)
          · exact ⟨ψ, List.mem_of_mem_take hψ, a⟩
          · exact ⟨ψ, List.mem_of_mem_drop hψ, a⟩
        · rintro ⟨ψ, hψ, a⟩
          have : ψ ∈ l.take (l.length / 2) ++ l.drop (l.length / 2) := by
            rw [List.take_append_drop]; exact hψ
          rcases List.mem_append.1 this with h | h
          · exact Or.inl ⟨ψ, h, a⟩
          · exact Or.inr ⟨ψ, h, a⟩
      · simp only [Formula.depth]; omega
      · simp only [leafCount]
        rw [hs1] at c1; rw [hs2] at c2
        calc leafCount Φ1 + leafCount Φ2 ≤ l.length / 2 * B + (l.length - l.length / 2) * B := by omega
          _ = l.length * B := by rw [← Nat.add_mul]; congr 1; omega

theorem exists_eq {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Bool) :
    ∃ E : Formula (DMLeaf (Fin n)), (∀ x, E.eval dmVal x = true ↔ x = v) ∧
      E.depth ≤ Nat.clog 2 n ∧ leafCount E ≤ n := by
  obtain ⟨Φ, e, d, c⟩ := tree_and (ι := Fin n) 0 1 (Nat.clog 2 n)
    (List.ofFn (fun j : Fin n => (Formula.leaf (DMLeaf.lit j (v j)) : Formula (DMLeaf (Fin n)))))
    (by simp; omega) (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n)
    (by intro ψ hψ; simp [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ; simp [Formula.depth])
    (by intro ψ hψ; simp [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ; simp [leafCount])
  refine ⟨Φ, ?_, by simpa using d, by simpa using c⟩
  intro x
  rw [e]
  constructor
  · intro h
    funext j
    have := h (Formula.leaf (DMLeaf.lit j (v j)) : Formula (DMLeaf (Fin n))) (by simp [List.mem_ofFn])
    cases hv : v j <;> simp [Formula.eval, dmVal, hv] at this <;> simpa [hv] using this
  · rintro rfl ψ hψ
    simp [List.mem_ofFn] at hψ
    obtain ⟨j, rfl⟩ := hψ
    cases hv : x j <;> simp [Formula.eval, dmVal, hv]

theorem exists_ne {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Bool) :
    ∃ E : Formula (DMLeaf (Fin n)), (∀ x, E.eval dmVal x = true ↔ x ≠ v) ∧
      E.depth ≤ Nat.clog 2 n ∧ leafCount E ≤ n := by
  obtain ⟨Φ, e, d, c⟩ := tree_or (ι := Fin n) 0 1 (Nat.clog 2 n)
    (List.ofFn (fun j : Fin n => (Formula.leaf (DMLeaf.lit j (!v j)) : Formula (DMLeaf (Fin n)))))
    (by simp; omega) (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n)
    (by intro ψ hψ; simp [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ; simp [Formula.depth])
    (by intro ψ hψ; simp [List.mem_ofFn] at hψ; obtain ⟨j, rfl⟩ := hψ; simp [leafCount])
  refine ⟨Φ, ?_, by simpa using d, by simpa using c⟩
  intro x
  rw [e]
  constructor
  · rintro ⟨ψ, hψ, h⟩ rfl
    simp [List.mem_ofFn] at hψ
    obtain ⟨j, rfl⟩ := hψ
    cases hv : x j <;> simp [Formula.eval, dmVal, hv] at h
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    funext j
    have := hcon _ (by simp [List.mem_ofFn] : (Formula.leaf (DMLeaf.lit j (!v j)) : Formula (DMLeaf (Fin n))) ∈ _)
    cases hv : v j <;> simp [Formula.eval, dmVal, hv] at this <;> simpa [hv] using this


def substL {ι κ : Type} (ρ : ι → κ ⊕ Bool) : DMLeaf ι → DMLeaf κ
  | .lit j b => match ρ j with
      | .inl k => .lit k b
      | .inr c => .const (if b then c else !c)
  | .const b => .const b

def mapF {Λ Λ' : Type} (g : Λ → Λ') : Formula Λ → Formula Λ'
  | .leaf l => .leaf (g l)
  | .and a b => .and (mapF g a) (mapF g b)
  | .or a b => .or (mapF g a) (mapF g b)

theorem mapF_depth {Λ Λ' : Type} (g : Λ → Λ') : ∀ φ : Formula Λ, (mapF g φ).depth = φ.depth
  | .leaf _ => rfl
  | .and a b => by simp only [mapF, Formula.depth, mapF_depth g a, mapF_depth g b]
  | .or a b => by simp only [mapF, Formula.depth, mapF_depth g a, mapF_depth g b]

theorem mapF_leafCount {Λ Λ' : Type} (g : Λ → Λ') : ∀ φ : Formula Λ, leafCount (mapF g φ) = leafCount φ
  | .leaf _ => rfl
  | .and a b => by simp only [mapF, leafCount, mapF_leafCount g a, mapF_leafCount g b]
  | .or a b => by simp only [mapF, leafCount, mapF_leafCount g a, mapF_leafCount g b]

theorem substL_val {ι κ : Type} (ρ : ι → κ ⊕ Bool) (w : ι → Bool) (x : κ → Bool)
    (h : ∀ j, w j = Sum.elim x id (ρ j)) (l : DMLeaf ι) : dmVal (substL ρ l) x = dmVal l w := by
  cases l with
  | lit j b =>
    have hj := h j
    simp only [substL]
    rcases hr : ρ j with k | c
    · rw [hr] at hj; simp [dmVal, hj]
    · rw [hr] at hj; simp [dmVal, hj]
  | const b => rfl

theorem mapF_eval {ι κ : Type} (ρ : ι → κ ⊕ Bool) (w : ι → Bool) (x : κ → Bool)
    (h : ∀ j, w j = Sum.elim x id (ρ j)) :
    ∀ φ : Formula (DMLeaf ι), (mapF (substL ρ) φ).eval dmVal x = φ.eval dmVal w
  | .leaf l => substL_val ρ w x h l
  | .and a b => by simp only [mapF, Formula.eval, mapF_eval ρ w x h a, mapF_eval ρ w x h b]
  | .or a b => by simp only [mapF, Formula.eval, mapF_eval ρ w x h a, mapF_eval ρ w x h b]

def vars {ι : Type} [DecidableEq ι] : Formula (DMLeaf ι) → Finset ι
  | .leaf (.lit j _) => {j}
  | .leaf (.const _) => ∅
  | .and a b => vars a ∪ vars b
  | .or a b => vars a ∪ vars b

theorem card_vars_le {ι : Type} [DecidableEq ι] : ∀ φ : Formula (DMLeaf ι), (vars φ).card ≤ leafCount φ
  | .leaf (.lit j _) => by simp [vars, leafCount]
  | .leaf (.const _) => by simp [vars, leafCount]
  | .and a b => by
    have := card_vars_le a; have := card_vars_le b
    have := Finset.card_union_le (vars a) (vars b)
    simp only [vars, leafCount]; omega
  | .or a b => by
    have := card_vars_le a; have := card_vars_le b
    have := Finset.card_union_le (vars a) (vars b)
    simp only [vars, leafCount]; omega

theorem eval_congr {ι : Type} [DecidableEq ι] (x y : ι → Bool) :
    ∀ φ : Formula (DMLeaf ι), (∀ j ∈ vars φ, x j = y j) → φ.eval dmVal x = φ.eval dmVal y
  | .leaf (.lit j b), h => by
    have := h j (by simp [vars]); simp [Formula.eval, dmVal, this]
  | .leaf (.const _), _ => rfl
  | .and a b, h => by
    simp only [Formula.eval]
    rw [eval_congr x y a (fun j hj => h j (by simp [vars, hj])),
      eval_congr x y b (fun j hj => h j (by simp [vars, hj]))]
  | .or a b, h => by
    simp only [Formula.eval]
    rw [eval_congr x y a (fun j hj => h j (by simp [vars, hj])),
      eval_congr x y b (fun j hj => h j (by simp [vars, hj]))]

theorem comb {P Q : Type} [DecidableEq P] [DecidableEq Q] (M : P → Q → Bool) :
    ∀ (N : ℕ) (R : Finset P) (C : Finset Q) (k1 k2 : ℕ), R.card + C.card ≤ N →
      R.card < 2 ^ k1 → C.card < 2 ^ k2 →
      (∃ S ⊆ C, S.card ≤ k1 ∧ ∀ p ∈ R, ∃ q ∈ S, M p q = false) ∨
      (∃ T ⊆ R, T.card ≤ k2 ∧ ∀ q ∈ C, ∃ p ∈ T, M p q = true) := by
  intro N
  induction N with
  | zero =>
    intro R C k1 k2 hN _ _
    left
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro p hp
    have : R.card = 0 := by omega
    rw [Finset.card_eq_zero] at this; simp [this] at hp
  | succ N ih =>
    intro R C k1 k2 hN hR hC
    by_cases hRe : R = ∅
    · left
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [hRe]⟩
    by_cases hCe : C = ∅
    · right
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [hCe]⟩
    have hRp : 0 < R.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hRe)
    have hCp : 0 < C.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hCe)
    have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.2 hRe
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 hCe
    obtain ⟨k1', rfl⟩ : ∃ k1', k1 = k1' + 1 := by
      rcases k1 with _ | k1
      · rw [pow_zero] at hR; omega
      · exact ⟨k1, rfl⟩
    obtain ⟨k2', rfl⟩ : ∃ k2', k2 = k2' + 1 := by
      rcases k2 with _ | k2
      · rw [pow_zero] at hC; omega
      · exact ⟨k2, rfl⟩
    have hp1 : 2 ^ (k1' + 1) = 2 * 2 ^ k1' := by ring
    have hp2 : 2 ^ (k2' + 1) = 2 * 2 ^ k2' := by ring
    -- counting
    have hsum : (∑ q ∈ C, (R.filter (fun p => M p q = false)).card) +
        (∑ p ∈ R, (C.filter (fun q => M p q = true)).card) = R.card * C.card := by
      have e1 : (∑ p ∈ R, (C.filter (fun q => M p q = true)).card) =
          ∑ q ∈ C, (R.filter (fun p => M p q = true)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [e1, ← Finset.sum_add_distrib]
      have : ∀ q ∈ C, (R.filter (fun p => M p q = false)).card + (R.filter (fun p => M p q = true)).card = R.card := by
        intro q _
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p; by_cases h : M p q <;> simp [h]
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; simp_all
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    by_cases hcase : ∃ q ∈ C, R.card ≤ 2 * (R.filter (fun p => M p q = false)).card
    · obtain ⟨q, hq, hqz⟩ := hcase
      set R' := R.filter (fun p => M p q = true) with hR'
      have hcs : (R.filter (fun p => M p q = false)).card + R'.card = R.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext p; by_cases h : M p q <;> simp [h, hR']
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; simp_all
      have hR'c : R'.card ≤ R.card - 1 := by omega
      have hR'2 : R'.card < 2 ^ k1' := by omega
      rcases ih R' C k1' (k2' + 1) (by omega) hR'2 hC with ⟨S', hS'C, hS'c, hS'⟩ | ⟨T', hT'R, hT'c, hT'⟩
      · left
        refine ⟨insert q S', Finset.insert_subset hq hS'C, ?_, ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · intro p hp
          by_cases h : M p q = false
          · exact ⟨q, Finset.mem_insert_self _ _, h⟩
          · obtain ⟨q', hq', h'⟩ := hS' p (by simp [hR', hp]; simpa using h)
            exact ⟨q', Finset.mem_insert_of_mem hq', h'⟩
      · right
        exact ⟨T', hT'R.trans (Finset.filter_subset _ _), hT'c, hT'⟩
    · push Not at hcase
      have hlt : ∑ q ∈ C, 2 * (R.filter (fun p => M p q = false)).card < ∑ q ∈ C, R.card :=
        Finset.sum_lt_sum_of_nonempty hCne (fun q hq => by have := hcase q hq; omega)
      rw [← Finset.mul_sum] at hlt
      simp only [Finset.sum_const, smul_eq_mul] at hlt
      have hex : ∃ p ∈ R, C.card < 2 * (C.filter (fun q => M p q = true)).card := by
        by_contra hno
        push Not at hno
        have : ∑ p ∈ R, 2 * (C.filter (fun q => M p q = true)).card ≤ ∑ p ∈ R, C.card :=
          Finset.sum_le_sum (fun p hp => hno p hp)
        rw [← Finset.mul_sum] at this
        simp only [Finset.sum_const, smul_eq_mul] at this
        nlinarith [hsum]
      obtain ⟨p, hp, hpo⟩ := hex
      set C' := C.filter (fun q => M p q = false) with hC'
      have hcs : (C.filter (fun q => M p q = true)).card + C'.card = C.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext q; by_cases h : M p q <;> simp [h, hC']
        · rw [Finset.disjoint_filter]; intro q _ h1 h2; simp_all
      have hC'c : C'.card ≤ C.card - 1 := by omega
      have hC'2 : C'.card < 2 ^ k2' := by omega
      rcases ih R C' (k1' + 1) k2' (by omega) hR hC'2 with ⟨S', hS'C, hS'c, hS'⟩ | ⟨T', hT'R, hT'c, hT'⟩
      · left
        exact ⟨S', hS'C.trans (Finset.filter_subset _ _), hS'c, hS'⟩
      · right
        refine ⟨insert p T', Finset.insert_subset hp hT'R, ?_, ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · intro q hq
          by_cases h : M p q = true
          · exact ⟨p, Finset.mem_insert_self _ _, h⟩
          · obtain ⟨p', hp', h'⟩ := hT' q (by simp [hC', hq]; simpa using h)
            exact ⟨p', Finset.mem_insert_of_mem hp', h'⟩


theorem agr2_eval {n : ℕ} (f : (Fin n → Bool) → Option Bool) (u v : Fin n → Bool) :
    Agr2 f (Sum.elim u v) = if u ≠ v ∧ f u = f v then f u else none := by
  unfold Agr2
  simp only [Sum.elim_inl, Sum.elim_inr]
  rfl

theorem caseOne {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Option Bool)
    (H : Formula (DMLeaf (Fin n ⊕ Fin n))) (hH : Computes H (Agr2 f))
    (S : Finset (Fin n → Bool)) (hne : S.Nonempty)
    (hS : ∀ v ∈ S, f v = some true)
    (hcov : ∀ x, f x = some false → ∃ v ∈ S, H.eval dmVal (Sum.elim x v) = false)
    (hSn : S.card ≤ n) (hSl : S.card ≤ leafCount H) :
    ∃ G : Formula (DMLeaf (Fin n)), Computes G f ∧
      G.depth ≤ H.depth + Nat.clog 2 n + 1 ∧ leafCount G ≤ 2 * n * leafCount H := by
  choose E hE hEd hEc using exists_eq hn
  let ρ : (Fin n → Bool) → (Fin n ⊕ Fin n → Fin n ⊕ Bool) := fun v =>
    Sum.elim (fun j => Sum.inl j) (fun j => Sum.inr (v j))
  let Hv : (Fin n → Bool) → Formula (DMLeaf (Fin n)) := fun v => mapF (substL (ρ v)) H
  have hHv : ∀ v x, (Hv v).eval dmVal x = H.eval dmVal (Sum.elim x v) := by
    intro v x
    exact mapF_eval (ρ v) (Sum.elim x v) x (by intro j; cases j <;> simp [ρ]) H
  have hl : S.toList.length = S.card := Finset.length_toList S
  obtain ⟨Φ, e, d, c⟩ := tree_and (ι := Fin n) (max H.depth (Nat.clog 2 n) + 1)
    (leafCount H + n) (min H.depth (Nat.clog 2 n))
    (S.toList.map (fun v => Formula.or (Hv v) (E v)))
    (by simpa using hne.ne_empty)
    (by
      rw [List.length_map, hl]
      rcases le_total H.depth (Nat.clog 2 n) with h | h
      · rw [min_eq_left h]; exact hSl.trans (leafCount_le_pow H)
      · rw [min_eq_right h]; exact hSn.trans (Nat.le_pow_clog (by norm_num) n))
    (by
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, _, rfl⟩ := hψ
      simp only [Formula.depth, Hv, mapF_depth]
      have := hEd v; omega)
    (by
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, _, rfl⟩ := hψ
      simp only [leafCount, Hv, mapF_leafCount]
      have := hEc v; omega)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x b hx
    rw [Bool.eq_iff_iff]
    cases b
    · simp only [Bool.false_eq_true, iff_false]
      intro htrue
      rw [e] at htrue
      obtain ⟨v, hv, hcv⟩ := hcov x hx
      have := htrue (Formula.or (Hv v) (E v)) (by
        simp only [List.mem_map, Finset.mem_toList]; exact ⟨v, hv, rfl⟩)
      simp only [Formula.eval, Bool.or_eq_true, hHv, hcv, hE] at this
      rcases this with h | h
      · simp at h
      · subst h; rw [hS x hv] at hx; simp at hx
    · simp only [iff_true]
      rw [e]
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, hv, rfl⟩ := hψ
      simp only [Formula.eval, Bool.or_eq_true, hHv, hE]
      by_cases hxv : x = v
      · exact Or.inr hxv
      · left
        have := hH (Sum.elim x v) true (by
          rw [agr2_eval]; simp [hxv, hx, hS v hv])
        exact this
  · have : Φ.depth ≤ max H.depth (Nat.clog 2 n) + 1 + min H.depth (Nat.clog 2 n) := d
    omega
  · rw [List.length_map, hl] at c
    have h1 := leafCount_pos H
    calc leafCount Φ ≤ S.card * (leafCount H + n) := c
      _ ≤ 2 * n * leafCount H := by
        have h2 : S.card * leafCount H ≤ n * leafCount H := Nat.mul_le_mul_right _ hSn
        have h3 : S.card * n ≤ leafCount H * n := Nat.mul_le_mul_right _ hSl
        nlinarith

theorem caseTwo {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Option Bool)
    (H : Formula (DMLeaf (Fin n ⊕ Fin n))) (hH : Computes H (Agr2 f))
    (S : Finset (Fin n → Bool)) (hne : S.Nonempty)
    (hS : ∀ v ∈ S, f v = some false)
    (hcov : ∀ x, f x = some true → ∃ v ∈ S, H.eval dmVal (Sum.elim v x) = true)
    (hSn : S.card ≤ n) (hSl : S.card ≤ leafCount H) :
    ∃ G : Formula (DMLeaf (Fin n)), Computes G f ∧
      G.depth ≤ H.depth + Nat.clog 2 n + 1 ∧ leafCount G ≤ 2 * n * leafCount H := by
  choose E hE hEd hEc using exists_ne hn
  let ρ : (Fin n → Bool) → (Fin n ⊕ Fin n → Fin n ⊕ Bool) := fun v =>
    Sum.elim (fun j => Sum.inr (v j)) (fun j => Sum.inl j)
  let Hv : (Fin n → Bool) → Formula (DMLeaf (Fin n)) := fun v => mapF (substL (ρ v)) H
  have hHv : ∀ v x, (Hv v).eval dmVal x = H.eval dmVal (Sum.elim v x) := by
    intro v x
    exact mapF_eval (ρ v) (Sum.elim v x) x (by intro j; cases j <;> simp [ρ]) H
  have hl : S.toList.length = S.card := Finset.length_toList S
  obtain ⟨Φ, e, d, c⟩ := tree_or (ι := Fin n) (max H.depth (Nat.clog 2 n) + 1)
    (leafCount H + n) (min H.depth (Nat.clog 2 n))
    (S.toList.map (fun v => Formula.and (Hv v) (E v)))
    (by simpa using hne.ne_empty)
    (by
      rw [List.length_map, hl]
      rcases le_total H.depth (Nat.clog 2 n) with h | h
      · rw [min_eq_left h]; exact hSl.trans (leafCount_le_pow H)
      · rw [min_eq_right h]; exact hSn.trans (Nat.le_pow_clog (by norm_num) n))
    (by
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, _, rfl⟩ := hψ
      simp only [Formula.depth, Hv, mapF_depth]
      have := hEd v; omega)
    (by
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, _, rfl⟩ := hψ
      simp only [leafCount, Hv, mapF_leafCount]
      have := hEc v; omega)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x b hx
    rw [Bool.eq_iff_iff]
    cases b
    · simp only [Bool.false_eq_true, iff_false]
      intro htrue
      rw [e] at htrue
      obtain ⟨ψ, hψ, hψt⟩ := htrue
      simp only [List.mem_map, Finset.mem_toList] at hψ
      obtain ⟨v, hv, rfl⟩ := hψ
      simp only [Formula.eval, Bool.and_eq_true, hHv, hE] at hψt
      obtain ⟨h1, h2⟩ := hψt
      have := hH (Sum.elim v x) false (by
        rw [agr2_eval]; simp [Ne.symm h2, hx, hS v hv])
      rw [this] at h1; simp at h1
    · simp only [iff_true]
      rw [e]
      obtain ⟨v, hv, hcv⟩ := hcov x hx
      refine ⟨Formula.and (Hv v) (E v), ?_, ?_⟩
      · simp only [List.mem_map, Finset.mem_toList]; exact ⟨v, hv, rfl⟩
      · simp only [Formula.eval, Bool.and_eq_true, hHv, hE]
        refine ⟨hcv, ?_⟩
        intro h; subst h; rw [hS x hv] at hx; simp at hx
  · have : Φ.depth ≤ max H.depth (Nat.clog 2 n) + 1 + min H.depth (Nat.clog 2 n) := d
    omega
  · rw [List.length_map, hl] at c
    have h1 := leafCount_pos H
    calc leafCount Φ ≤ S.card * (leafCount H + n) := c
      _ ≤ 2 * n * leafCount H := by
        have h2 : S.card * leafCount H ≤ n * leafCount H := Nat.mul_le_mul_right _ hSn
        have h3 : S.card * n ≤ leafCount H * n := Nat.mul_le_mul_right _ hSl
        nlinarith


theorem main {n : ℕ} (f : (Fin n → Bool) → Option Bool)
    (h0 : 2 ≤ (Finset.univ.filter (fun x => f x = some false)).card)
    (h1 : 2 ≤ (Finset.univ.filter (fun x => f x = some true)).card)
    (H : Formula (DMLeaf (Fin n ⊕ Fin n))) (hH : Computes H (Agr2 f)) :
    ∃ G : Formula (DMLeaf (Fin n)), Computes G f ∧
      G.depth ≤ H.depth + Nat.clog 2 n + 1 ∧ leafCount G ≤ 2 * n * leafCount H := by
  set F0 := Finset.univ.filter (fun x : Fin n → Bool => f x = some false) with hF0
  set F1 := Finset.univ.filter (fun x : Fin n → Bool => f x = some true) with hF1
  have hcardU : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_filter]; intro x _ a b; rw [a] at b; simp at b
  have hsum : F0.card + F1.card ≤ 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hcardU]; exact Finset.card_le_univ _
  have hn : 1 ≤ n := by
    by_contra hcon
    have : n = 0 := by omega
    subst this; simp at hsum; omega
  have hF0lt : F0.card < 2 ^ n := by omega
  have hF1lt : F1.card < 2 ^ n := by omega
  have hℓ := leafCount_pos H
  let W := vars H
  let A : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inl j ∈ W)
  let B : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ W)
  have hAB : A.card + B.card ≤ leafCount H := by
    have : (A.disjSum B).card ≤ W.card := Finset.card_le_card (by
      intro j hj
      rcases j with j | j <;> simp [Finset.mem_disjSum, A, B] at hj ⊢ <;> assumption)
    rw [Finset.card_disjSum] at this
    exact this.trans (card_vars_le H)
  have hdepU : ∀ x x' v, (∀ j ∈ A, x j = x' j) →
      H.eval dmVal (Sum.elim x v) = H.eval dmVal (Sum.elim x' v) := by
    intro x x' v h
    apply eval_congr
    intro j hj
    cases j with
    | inl i => exact h i (by simp [A, W, hj])
    | inr i => rfl
  have hdepV : ∀ u y y', (∀ j ∈ B, y j = y' j) →
      H.eval dmVal (Sum.elim u y) = H.eval dmVal (Sum.elim u y') := by
    intro u y y' h
    apply eval_congr
    intro j hj
    cases j with
    | inl i => rfl
    | inr i => exact h i (by simp [B, W, hj])
  -- representatives of rows
  obtain ⟨R, hRs, hRinj, hRimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun (x : Fin n → Bool) (j : A) => x j) (↑F0) (F0.image (fun (x : Fin n → Bool) (j : A) => x j))
    (by intro y hy; simpa using hy)
  have hRsub : R ⊆ F0 := Finset.coe_subset.1 hRs
  have hRcard : R.card ≤ 2 ^ A.card := by
    rw [← Finset.card_image_of_injOn hRinj, hRimg]
    calc _ ≤ Fintype.card (A → Bool) := Finset.card_le_univ _
      _ = 2 ^ A.card := by simp
  have hRcov : ∀ x ∈ F0, ∃ x' ∈ R, ∀ j ∈ A, x' j = x j := by
    intro x hx
    have : (fun (j : A) => x j) ∈ R.image (fun (x : Fin n → Bool) (j : A) => x j) := by
      rw [hRimg]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨x', hx', hk⟩ := Finset.mem_image.1 this
    exact ⟨x', hx', fun j hj => congr_fun hk ⟨j, hj⟩⟩
  obtain ⟨C, hCs, hCinj, hCimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun (x : Fin n → Bool) (j : B) => x j) (↑F1) (F1.image (fun (x : Fin n → Bool) (j : B) => x j))
    (by intro y hy; simpa using hy)
  have hCsub : C ⊆ F1 := Finset.coe_subset.1 hCs
  have hCcard : C.card ≤ 2 ^ B.card := by
    rw [← Finset.card_image_of_injOn hCinj, hCimg]
    calc _ ≤ Fintype.card (B → Bool) := Finset.card_le_univ _
      _ = 2 ^ B.card := by simp
  have hCcov : ∀ x ∈ F1, ∃ x' ∈ C, ∀ j ∈ B, x' j = x j := by
    intro x hx
    have : (fun (j : B) => x j) ∈ C.image (fun (x : Fin n → Bool) (j : B) => x j) := by
      rw [hCimg]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨x', hx', hk⟩ := Finset.mem_image.1 this
    exact ⟨x', hx', fun j hj => congr_fun hk ⟨j, hj⟩⟩
  have hF0ne : F0.Nonempty := Finset.card_pos.1 (by omega)
  have hF1ne : F1.Nonempty := Finset.card_pos.1 (by omega)
  have hRne : R.Nonempty := by
    obtain ⟨x, hx⟩ := hF0ne
    obtain ⟨x', hx', _⟩ := hRcov x hx
    exact ⟨x', hx'⟩
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hF1ne
    obtain ⟨x', hx', _⟩ := hCcov x hx
    exact ⟨x', hx'⟩
  have hA2 := Nat.two_pow_pos A.card
  have hB2 := Nat.two_pow_pos B.card
  have hk1 : R.card < 2 ^ (min n (A.card + 1)) := by
    rcases le_total n (A.card + 1) with h | h
    · rw [min_eq_left h]; exact lt_of_le_of_lt (Finset.card_le_card hRsub) hF0lt
    · rw [min_eq_right h, pow_succ]; omega
  have hk2 : C.card < 2 ^ (min n (B.card + 1)) := by
    rcases le_total n (B.card + 1) with h | h
    · rw [min_eq_left h]; exact lt_of_le_of_lt (Finset.card_le_card hCsub) hF1lt
    · rw [min_eq_right h, pow_succ]; omega
  rcases comb (fun p q => H.eval dmVal (Sum.elim p q)) (R.card + C.card) R C
      (min n (A.card + 1)) (min n (B.card + 1)) le_rfl hk1 hk2 with
    ⟨S, hSC, hSc, hScov⟩ | ⟨T, hTR, hTc, hTcov⟩
  · have hSne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hRne
      obtain ⟨q, hq, _⟩ := hScov p hp
      exact ⟨q, hq⟩
    refine caseOne hn f H hH S hSne ?_ ?_ ((hSc.trans (min_le_left _ _))) ?_
    · intro v hv
      have := hCsub (hSC hv)
      simpa [hF1] using this
    · intro x hx
      have hxF : x ∈ F0 := by simp [hF0, hx]
      obtain ⟨x', hx', hag⟩ := hRcov x hxF
      obtain ⟨q, hq, hM⟩ := hScov x' hx'
      exact ⟨q, hq, by rw [hdepU x x' q (fun j hj => (hag j hj).symm)]; exact hM⟩
    · by_cases hb : B.card = 0
      · have : S.card ≤ C.card := Finset.card_le_card hSC
        rw [hb] at hCcard; simp at hCcard; omega
      · have := hSc.trans (min_le_right _ _); omega
  · have hTne : T.Nonempty := by
      obtain ⟨q, hq⟩ := hCne
      obtain ⟨p, hp, _⟩ := hTcov q hq
      exact ⟨p, hp⟩
    refine caseTwo hn f H hH T hTne ?_ ?_ ((hTc.trans (min_le_left _ _))) ?_
    · intro v hv
      have := hRsub (hTR hv)
      simpa [hF0] using this
    · intro x hx
      have hxF : x ∈ F1 := by simp [hF1, hx]
      obtain ⟨x', hx', hag⟩ := hCcov x hxF
      obtain ⟨p, hp, hM⟩ := hTcov x' hx'
      exact ⟨p, hp, by rw [hdepV p x x' (fun j hj => (hag j hj).symm)]; exact hM⟩
    · by_cases ha : A.card = 0
      · have : T.card ≤ R.card := Finset.card_le_card hTR
        rw [ha] at hRcard; simp at hRcard; omega
      · have := hTc.trans (min_le_right _ _); omega

theorem exAnd {ι : Type} : ∀ l : List (Formula (DMLeaf ι)), ∃ Φ : Formula (DMLeaf ι),
    ∀ x, Φ.eval dmVal x = true ↔ ∀ ψ ∈ l, ψ.eval dmVal x = true
  | [] => ⟨Formula.leaf (DMLeaf.const true), by intro x; simp [Formula.eval, dmVal]⟩
  | ψ :: l => by
    obtain ⟨Φ, h⟩ := exAnd l
    refine ⟨Formula.and ψ Φ, ?_⟩
    intro x
    simp [Formula.eval, h]

theorem exOr {ι : Type} : ∀ l : List (Formula (DMLeaf ι)), ∃ Φ : Formula (DMLeaf ι),
    ∀ x, Φ.eval dmVal x = true ↔ ∃ ψ ∈ l, ψ.eval dmVal x = true
  | [] => ⟨Formula.leaf (DMLeaf.const false), by intro x; simp [Formula.eval, dmVal]⟩
  | ψ :: l => by
    obtain ⟨Φ, h⟩ := exOr l
    refine ⟨Formula.or ψ Φ, ?_⟩
    intro x
    simp [Formula.eval, h]

theorem exists_formula {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Option Bool) :
    ∃ φ : Formula (DMLeaf ι), Computes φ g := by
  have hmin : ∀ y : ι → Bool, ∃ Φ : Formula (DMLeaf ι), ∀ x, Φ.eval dmVal x = true ↔ x = y := by
    intro y
    obtain ⟨Φ, h⟩ := exAnd (Finset.univ.toList.map
      (fun j => (Formula.leaf (DMLeaf.lit j (y j)) : Formula (DMLeaf ι))))
    refine ⟨Φ, fun x => ?_⟩
    rw [h]
    constructor
    · intro hx
      funext j
      have := hx _ (List.mem_map.2 ⟨j, by simp, rfl⟩)
      cases hv : y j <;> simp [Formula.eval, dmVal, hv] at this <;> simpa [hv] using this
    · rintro rfl ψ hψ
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hψ
      cases hv : x j <;> simp [Formula.eval, dmVal, hv]
  choose M hM using hmin
  obtain ⟨Φ, h⟩ := exOr ((Finset.univ.filter (fun y => g y = some true)).toList.map M)
  refine ⟨Φ, ?_⟩
  intro x b hx
  rw [Bool.eq_iff_iff]
  cases b
  · simp only [Bool.false_eq_true, iff_false]
    intro ht
    rw [h] at ht
    obtain ⟨ψ, hψ, hψt⟩ := ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hψ
    rw [hM] at hψt
    subst hψt
    simp at hy
    rw [hx] at hy; simp at hy
  · simp only [iff_true]
    rw [h]
    exact ⟨M x, List.mem_map.2 ⟨x, by simp [hx], rfl⟩, (hM x x).2 rfl⟩

end Dev.T15

theorem chk_theorem_1_5 (n : ℕ) (f : (Fin n → Bool) → Option Bool)
    (h0 : 2 ≤ (Finset.univ.filter (fun x => f x = some false)).card)
    (h1 : 2 ≤ (Finset.univ.filter (fun x => f x = some true)).card) :
    D f ≤ D (Agr2 f) + Nat.clog 2 n + 1 ∧ L f ≤ 2 * n * L (Agr2 f) := by
  constructor
  · have hne : {d | ∃ φ : Formula (DMLeaf (Fin n ⊕ Fin n)), Computes φ (Agr2 f) ∧ φ.depth = d}.Nonempty := by
      obtain ⟨φ, h⟩ := Dev.T15.exists_formula (Agr2 f); exact ⟨_, φ, h, rfl⟩
    have hmem : D (Agr2 f) ∈ {d | ∃ φ : Formula (DMLeaf (Fin n ⊕ Fin n)), Computes φ (Agr2 f) ∧ φ.depth = d} :=
      Nat.sInf_mem hne
    obtain ⟨H, hH, hd⟩ := hmem
    obtain ⟨G, hG, hGd, _⟩ := Dev.T15.main f h0 h1 H hH
    have : D f ≤ G.depth := Nat.sInf_le ⟨G, hG, rfl⟩
    omega
  · have hne : {l | ∃ φ : Formula (DMLeaf (Fin n ⊕ Fin n)), Computes φ (Agr2 f) ∧ leafCount φ = l}.Nonempty := by
      obtain ⟨φ, h⟩ := Dev.T15.exists_formula (Agr2 f); exact ⟨_, φ, h, rfl⟩
    have hmem : L (Agr2 f) ∈ {l | ∃ φ : Formula (DMLeaf (Fin n ⊕ Fin n)), Computes φ (Agr2 f) ∧ leafCount φ = l} :=
      Nat.sInf_mem hne
    obtain ⟨H, hH, hd⟩ := hmem
    obtain ⟨G, hG, _, hGc⟩ := Dev.T15.main f h0 h1 H hH
    have : L f ≤ leafCount G := Nat.sInf_le ⟨G, hG, rfl⟩
    rw [← hd]
    exact this.trans hGc

end OneOfManyCC.Supplement
end

theorem solution : type_of% @OneOfManyCC.Supplement.chk_theorem_1_5 := @OneOfManyCC.Supplement.chk_theorem_1_5
