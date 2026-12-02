-- Prove2me | solution 1 for OneOfManyCC.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:10:24.296162+00:00
-- url     : https://prove2.me/submissions/99136053-b5c2-4345-9b67-a6990e6f0e56

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Definitions.hex_42.hex_fe.Def_OneOfManyCC_Solvable
import Definitions.hex_66.hex_e1.Def_OneOfManyCC_mass
import Definitions.hex_b2.hex_93.Def_OneOfManyCC_Hybrid
import Theorems.hex_d0.hex_c6.Thm_OneOfManyCC_hybrid_gain
import Theorems.hex_36.hex_8a.Thm_OneOfManyCC_forced_rectangle_solvable
import Theorems.hex_16.hex_10.Thm_OneOfManyCC_lemma_5_1

section
namespace OneOfManyCC
namespace Dev.Prot

open Protocol

def chainB {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) : List B → Protocol A B O
  | [] => Protocol.leaf o₀
  | b :: l => Protocol.bob (fun y => decide (y = b)) (chainB o₀ oB l) (Protocol.leaf (oB b))

theorem chainB_eval {A B O : Type} [DecidableEq B] (o₀ : O) (oB : B → O) (x : A) :
    ∀ (l : List B) (y : B), y ∈ l → (chainB (A := A) o₀ oB l).eval x y = oB y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro y hy
    by_cases h : y = b
    · subst h; simp [chainB, Protocol.eval]
    · have : y ∈ l := by simpa [h] using hy
      simp [chainB, Protocol.eval, h, ih y this]

def chainA {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) : List A →
    Protocol A B O
  | [] => Protocol.leaf o₀
  | a :: l => Protocol.alice (fun x => decide (x = a)) (chainA o₀ sub l) (sub a)

theorem chainA_eval {A B O : Type} [DecidableEq A] (o₀ : O) (sub : A → Protocol A B O) (y : B) :
    ∀ (l : List A) (x : A), x ∈ l → (chainA o₀ sub l).eval x y = (sub x).eval x y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons b l ih =>
    intro x hx
    by_cases h : x = b
    · subst h; simp [chainA, Protocol.eval]
    · have : x ∈ l := by simpa [h] using hx
      simp [chainA, Protocol.eval, h, ih x this]

theorem exists_protocol {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨o₀, -⟩ := hR a₀ b₀
  refine ⟨chainA o₀ (fun a => chainB o₀ (fun b => Classical.choose (hR a b))
    (Finset.univ : Finset B).toList) (Finset.univ : Finset A).toList, ?_⟩
  intro x _ y _
  rw [chainA_eval _ _ _ _ x (by simp), chainB_eval _ _ _ _ y (by simp)]
  exact Classical.choose_spec (hR x y)

theorem exists_opt {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : A → B → O → Prop) (hR : IsTotal R) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = CC R := by
  obtain ⟨P, hP⟩ := exists_protocol R hR
  have hne : {d | ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧ P.depth = d}.Nonempty :=
    ⟨P.depth, P, hP, rfl⟩
  exact Nat.sInf_mem hne

/-- Totality of `OneOut k R` for `1 ≤ k`. -/
theorem oneOut_total {A B O : Type} (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk : 1 ≤ k) :
    IsTotal (OneOut k R) := by
  intro X Y
  obtain ⟨o, ho⟩ := hR (X ⟨0, hk⟩) (Y ⟨0, hk⟩)
  exact ⟨(⟨0, hk⟩, o), ho⟩

end Dev.Prot

namespace Dev.Prot

end Dev.Prot
end OneOfManyCC
end

section
namespace OneOfManyCC.Dev.Avg

open Classical in
theorem side {A : Type} [Fintype A] {k : ℕ} (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (i : Fin k)
    (F : (Fin k → A) → ℝ) :
    ∑ X : Fin k → A, (∏ l, μ (X l)) * ∑ a, μ a * F (Function.update X i a)
      = ∑ X : Fin k → A, (∏ l, μ (X l)) * F X := by
  let e := Equiv.piSplitAt i (fun _ : Fin k => A)
  have hs : ∀ G : (Fin k → A) → ℝ, ∑ X, G X = ∑ p : A × ({j // j ≠ i} → A), G (e.symm p) :=
    fun G => (Equiv.sum_comp e.symm G).symm
  have hp : ∀ p : A × ({j // j ≠ i} → A), ∏ l, μ (e.symm p l) = μ p.1 * ∏ l : {j // j ≠ i}, μ (p.2 l) := by
    intro p
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 1
    · simp [e, Equiv.piSplitAt]
    · apply Finset.prod_congr rfl
      intro l _
      simp [e, Equiv.piSplitAt, l.2]
  have hu : ∀ (p : A × ({j // j ≠ i} → A)) (a : A),
      Function.update (e.symm p) i a = e.symm (a, p.2) := by
    intro p a
    funext j
    by_cases h : j = i
    · subst h; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, h]
  rw [hs, hs (fun X => (∏ l, μ (X l)) * F X)]
  simp only [hp, hu]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only
  set R : ({j // j ≠ i} → A) → ℝ := fun y => ∏ l, μ (y l) with hR
  set S : ({j // j ≠ i} → A) → ℝ := fun y => ∑ x_1, μ x_1 * F (e.symm (x_1, y)) with hS
  calc _ = ∑ c, μ c * ∑ y, R y * S y := by
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    _ = ∑ y, R y * S y := by rw [← Finset.sum_mul, hμ, one_mul]
    _ = ∑ y, ∑ a, μ a * (R y * F (e.symm (a, y))) := by
        apply Finset.sum_congr rfl; intro y _
        rw [hS]; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro y _
        ring

theorem avg_resample {A B : Type} [Fintype A] [Fintype B] {k : ℕ} (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A)
    (ν : B → ℝ) (hν : ν ∈ stdSimplex ℝ B) (i : Fin k) (D : (Fin k → A) → (Fin k → B) → ℝ) (ε : ℝ)
    (h : ε ≤ ∑ XY : (Fin k → A) × (Fin k → B), ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) * D XY.1 XY.2) :
    ∃ (X₀ : Fin k → A) (Y₀ : Fin k → B),
      ε ≤ ∑ a, ∑ b, μ a * ν b * D (Function.update X₀ i a) (Function.update Y₀ i b) := by
  classical
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨hν0, hν1⟩ := hν
  let P : (Fin k → A) → ℝ := fun X => ∏ l, μ (X l)
  let Q : (Fin k → B) → ℝ := fun Y => ∏ l, ν (Y l)
  let Ψ : (Fin k → A) → (Fin k → B) → ℝ := fun X Y =>
    ∑ a, ∑ b, μ a * ν b * D (Function.update X i a) (Function.update Y i b)
  have hP0 : ∀ X, 0 ≤ P X := fun X => Finset.prod_nonneg fun l _ => hμ0 _
  have hQ0 : ∀ Y, 0 ≤ Q Y := fun Y => Finset.prod_nonneg fun l _ => hν0 _
  have hPs : ∑ X, P X = 1 := by
    simp only [P]
    rw [← Fintype.prod_sum (fun (_ : Fin k) a => μ a)] <;> simp [hμ1]
  have hQs : ∑ Y, Q Y = 1 := by
    simp only [Q]
    rw [← Fintype.prod_sum (fun (_ : Fin k) b => ν b)] <;> simp [hν1]
  have key : ∑ XY : (Fin k → A) × (Fin k → B), (P XY.1 * Q XY.2) * D XY.1 XY.2
      = ∑ XY : (Fin k → A) × (Fin k → B), (P XY.1 * Q XY.2) * Ψ XY.1 XY.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have step1 : ∀ F : (Fin k → A) → ℝ,
        ∑ X, P X * F X = ∑ X, P X * ∑ a, μ a * F (Function.update X i a) :=
      fun F => (side μ hμ1 i F).symm
    have step2 : ∀ G : (Fin k → B) → ℝ,
        ∑ Y, Q Y * G Y = ∑ Y, Q Y * ∑ b, ν b * G (Function.update Y i b) :=
      fun G => (side ν hν1 i G).symm
    have e1 : ∑ X, ∑ Y, P X * Q Y * D X Y = ∑ X, P X * ∑ Y, Q Y * D X Y := by
      apply Finset.sum_congr rfl; intro X _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _; ring
    rw [e1, step1 (fun X => ∑ Y, Q Y * D X Y)]
    apply Finset.sum_congr rfl; intro X _
    have e2 : ∀ a, ∑ Y, Q Y * D (Function.update X i a) Y
        = ∑ Y, Q Y * ∑ b, ν b * D (Function.update X i a) (Function.update Y i b) :=
      fun a => step2 (fun Y => D (Function.update X i a) Y)
    simp only [e2, Ψ, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro Y _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have hw : ∑ XY : (Fin k → A) × (Fin k → B), P XY.1 * Q XY.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hPs, hQs, one_mul, mul_one]
  have hne : Nonempty ((Fin k → A) × (Fin k → B)) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have : ∑ XY : (Fin k → A) × (Fin k → B), P XY.1 * Q XY.2 = 0 := by
      haveI := hc; simp
    rw [hw] at this; exact one_ne_zero this
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset ((Fin k → A) × (Fin k → B)))
    (fun XY => Ψ XY.1 XY.2) Finset.univ_nonempty
  refine ⟨m.1, m.2, ?_⟩
  calc ε ≤ _ := h
    _ = ∑ XY : (Fin k → A) × (Fin k → B), (P XY.1 * Q XY.2) * Ψ XY.1 XY.2 := key
    _ ≤ ∑ XY : (Fin k → A) × (Fin k → B), (P XY.1 * Q XY.2) * Ψ m.1 m.2 := by
        apply Finset.sum_le_sum; intro XY _
        exact mul_le_mul_of_nonneg_left (hm XY (Finset.mem_univ _))
          (mul_nonneg (hP0 _) (hQ0 _))
    _ = Ψ m.1 m.2 := by rw [← Finset.sum_mul, hw, one_mul]


end OneOfManyCC.Dev.Avg
end

section
namespace OneOfManyCC
namespace Dev.L52

theorem announceB {A B O : Type} (φ : B → O) : ∀ (d : ℕ) (S : Finset O) (o₀ : O), S.card ≤ 2 ^ d →
    ∃ P : Protocol A B O, P.depth ≤ d ∧ ∀ x y, φ y ∈ S → P.eval x y = φ y := by
  classical
  intro d
  induction d with
  | zero =>
    intro S o₀ hS
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs⟩ := hne
      refine ⟨Protocol.leaf s, by simp [Protocol.depth], ?_⟩
      intro x y hy
      have := Finset.card_le_one.mp (by simpa using hS) _ hy _ hs
      simp [Protocol.eval, this]
    · refine ⟨Protocol.leaf o₀, by simp [Protocol.depth], ?_⟩
      intro x y hy
      exact absurd ⟨_, hy⟩ hne
  | succ d ih =>
    intro S o₀ hS
    obtain ⟨S₁, hS₁, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := min (2 ^ d) S.card)
      (min_le_right _ _)
    have hc2 : (S \ S₁).card ≤ 2 ^ d := by
      rw [Finset.card_sdiff_of_subset hS₁, hc]
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    obtain ⟨P₁, hd₁, h₁⟩ := ih S₁ o₀ (hc ▸ min_le_left _ _)
    obtain ⟨P₀, hd₀, h₀⟩ := ih (S \ S₁) o₀ hc2
    refine ⟨Protocol.bob (fun y => decide (φ y ∈ S₁)) P₀ P₁, ?_, ?_⟩
    · simp only [Protocol.depth]; omega
    · intro x y hy
      by_cases h : φ y ∈ S₁
      · simp [Protocol.eval, h, h₁ x y h]
      · simp only [Protocol.eval, h, decide_false, Bool.false_eq_true, if_false]
        exact h₀ x y (Finset.mem_sdiff.mpr ⟨hy, h⟩)

theorem announceA {A B O : Type} (φ : A → O) : ∀ (d : ℕ) (S : Finset O) (o₀ : O), S.card ≤ 2 ^ d →
    ∃ P : Protocol A B O, P.depth ≤ d ∧ ∀ x y, φ x ∈ S → P.eval x y = φ x := by
  classical
  intro d
  induction d with
  | zero =>
    intro S o₀ hS
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs⟩ := hne
      refine ⟨Protocol.leaf s, by simp [Protocol.depth], ?_⟩
      intro x y hy
      have := Finset.card_le_one.mp (by simpa using hS) _ hy _ hs
      simp [Protocol.eval, this]
    · refine ⟨Protocol.leaf o₀, by simp [Protocol.depth], ?_⟩
      intro x y hy
      exact absurd ⟨_, hy⟩ hne
  | succ d ih =>
    intro S o₀ hS
    obtain ⟨S₁, hS₁, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := min (2 ^ d) S.card)
      (min_le_right _ _)
    have hc2 : (S \ S₁).card ≤ 2 ^ d := by
      rw [Finset.card_sdiff_of_subset hS₁, hc]
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    obtain ⟨P₁, hd₁, h₁⟩ := ih S₁ o₀ (hc ▸ min_le_left _ _)
    obtain ⟨P₀, hd₀, h₀⟩ := ih (S \ S₁) o₀ hc2
    refine ⟨Protocol.alice (fun x => decide (φ x ∈ S₁)) P₀ P₁, ?_, ?_⟩
    · simp only [Protocol.depth]; omega
    · intro x y hy
      by_cases h : φ x ∈ S₁
      · simp [Protocol.eval, h, h₁ x y h]
      · simp only [Protocol.eval, h, decide_false, Bool.false_eq_true, if_false]
        exact h₀ x y (Finset.mem_sdiff.mpr ⟨hy, h⟩)


theorem hasIndex_unique {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    {w : List Bool} {j j' : Fin k} (h : P.HasIndex w j) (h' : P.HasIndex w j') : j = j' := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨o', ho'⟩ := h'
  rw [ho] at ho'
  simpa using (congrArg Prod.fst (Option.some.inj ho'))

def Lp {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O)) (i : Fin k)
    (X₀ : Fin k → A) (Y₀ : Fin k → B) : Set (List Bool) :=
  {w | ∃ j, P.HasIndex w j ∧ j ≠ i ∧
    ((j.val < i.val ∧ X₀ j ∈ P.projS w) ∨ (i.val < j.val ∧ Y₀ j ∉ P.projT w))}

theorem hyb_succ {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (i : Fin k) (X₀ : Fin k → A) (Y₀ : Fin k → B) (a : A) (b : B) :
    P.hybridLeaves (i.val + 1) (Function.update X₀ i a) (Function.update Y₀ i b) =
      Lp P i X₀ Y₀ ∪ {w | P.HasIndex w i ∧ a ∈ P.projS w} := by
  classical
  ext w
  simp only [Protocol.hybridLeaves, Lp, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · subst hji
      right
      refine ⟨hj, ?_⟩
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · simpa using h
      · omega
    · left
      have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      refine ⟨j, hj, hji, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
      · exact Or.inr ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
  · rintro (⟨j, hj, hji, h⟩ | ⟨hj, ha⟩)
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      refine ⟨j, hj, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
      · exact Or.inr ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
    · exact ⟨i, hj, Or.inl ⟨by omega, by simpa using ha⟩⟩

theorem hyb_zero {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (i : Fin k) (X₀ : Fin k → A) (Y₀ : Fin k → B) (a : A) (b : B) :
    P.hybridLeaves i.val (Function.update X₀ i a) (Function.update Y₀ i b) =
      Lp P i X₀ Y₀ ∪ {w | P.HasIndex w i ∧ b ∉ P.projT w} := by
  classical
  ext w
  simp only [Protocol.hybridLeaves, Lp, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · subst hji
      right
      refine ⟨hj, ?_⟩
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · simpa using h
    · left
      have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      refine ⟨j, hj, hji, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
      · exact Or.inr ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
  · rintro (⟨j, hj, hji, h⟩ | ⟨hj, ha⟩)
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      refine ⟨j, hj, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
      · exact Or.inr ⟨by omega, by simpa [Function.update_of_ne hji] using h2⟩
    · exact ⟨i, hj, Or.inr ⟨le_refl _, by simpa using ha⟩⟩

theorem hyb_sub_leaves {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (j : ℕ) (X : Fin k → A) (Y : Fin k → B) : P.hybridLeaves j X Y ⊆ P.leaves := by
  rintro w ⟨i, ⟨o, ho⟩, -⟩
  exact ⟨_, ho⟩

theorem compl_eq {A B O : Type} {k : ℕ} (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (i : Fin k) (X₀ : Fin k → A) (Y₀ : Fin k → B) (b : B) :
    P.leaves \ (Lp P i X₀ Y₀ ∪ {w | P.HasIndex w i ∧ b ∉ P.projT w}) =
      ({w | ∃ j, P.HasIndex w j ∧ j ≠ i} \ Lp P i X₀ Y₀) ∪ {w | P.HasIndex w i ∧ b ∈ P.projT w} := by
  ext w
  simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not]
  constructor
  · rintro ⟨⟨o, ho⟩, hL, hT⟩
    by_cases hji : o.1 = i
    · right
      exact ⟨⟨o.2, by rw [ho, ← hji]⟩, hT ⟨o.2, by rw [ho, ← hji]⟩⟩
    · left
      exact ⟨⟨o.1, ⟨o.2, ho⟩, hji⟩, hL⟩
  · rintro (⟨⟨j, hj, hji⟩, hL⟩ | ⟨hj, hb⟩)
    · refine ⟨?_, hL, fun hi => absurd (hasIndex_unique P hj hi) hji⟩
      obtain ⟨o, ho⟩ := hj
      exact ⟨_, ho⟩
    · refine ⟨?_, ?_, fun _ => hb⟩
      · obtain ⟨o, ho⟩ := hj
        exact ⟨_, ho⟩
      · rintro ⟨j, hj', hji, -⟩
        exact hji (hasIndex_unique P hj' hj)

end Dev.L52

open Dev.L52 in
theorem chk_lemma_5_2 {A B O : Type} [Fintype A] [Fintype B] [Fintype O] (R : A → B → O → Prop)
    (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ min (Fintype.card A) (Fintype.card B))
    (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (ν : B → ℝ) (hν : ν ∈ stdSimplex ℝ B) :
    ∃ (A' : Set A) (B' : Set B),
      Solvable k R A' B' ∧ 1 + (k : ℝ)⁻¹ ^ 2 ≤ mass μ A' + mass ν B' := by
  classical
  have hkA : 1 ≤ Fintype.card A := hk₁.trans (hk.trans (min_le_left _ _))
  have hkB : 1 ≤ Fintype.card B := hk₁.trans (hk.trans (min_le_right _ _))
  haveI : Nonempty A := Fintype.card_pos_iff.mp hkA
  haveI : Nonempty B := Fintype.card_pos_iff.mp hkB
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨o₀, -⟩ := hR a₀ b₀
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk₁
  have hεpos : 0 < (k : ℝ)⁻¹ ^ 2 := by positivity
  -- Case A: a heavy point of μ
  by_cases hA : ∃ x₀, (k : ℝ)⁻¹ ^ 2 ≤ μ x₀
  · obtain ⟨x₀, hx₀⟩ := hA
    refine ⟨{x₀}, Set.univ, ?_, ?_⟩
    · obtain ⟨P, hd, hP⟩ := announceB (A := A) (fun y => Classical.choose (hR x₀ y))
        (Nat.clog 2 (Fintype.card O)) Finset.univ o₀
        (by simpa using Nat.le_pow_clog one_lt_two (Fintype.card O))
      refine ⟨P, hd.trans (le_max_right _ _), ?_⟩
      intro x hx y _
      rw [Set.mem_singleton_iff.mp hx, hP x₀ y (Finset.mem_univ _)]
      exact Classical.choose_spec (hR x₀ y)
    · have h1 : mass μ {x₀} = μ x₀ := by simp [mass, Set.indicator]
      have h2 : mass ν Set.univ = 1 := by simp [mass, hν.2]
      rw [h1, h2]; linarith
  by_cases hB : ∃ y₀, (k : ℝ)⁻¹ ^ 2 ≤ ν y₀
  · obtain ⟨y₀, hy₀⟩ := hB
    refine ⟨Set.univ, {y₀}, ?_, ?_⟩
    · obtain ⟨P, hd, hP⟩ := announceA (B := B) (fun x => Classical.choose (hR x y₀))
        (Nat.clog 2 (Fintype.card O)) Finset.univ o₀
        (by simpa using Nat.le_pow_clog one_lt_two (Fintype.card O))
      refine ⟨P, hd.trans (le_max_right _ _), ?_⟩
      intro x _ y hy
      rw [Set.mem_singleton_iff.mp hy, hP x y₀ (Finset.mem_univ _)]
      exact Classical.choose_spec (hR x y₀)
    · have h1 : mass μ Set.univ = 1 := by simp [mass, hμ.2]
      have h2 : mass ν {y₀} = ν y₀ := by simp [mass, Set.indicator]
      rw [h1, h2]; linarith
  push_neg at hA hB
  -- Case B: the hybrid argument
  haveI : Nonempty (Fin k ↪ A) := Function.Embedding.nonempty_of_card_le (by
    simpa using hk.trans (min_le_left _ _))
  haveI : Nonempty (Fin k ↪ B) := Function.Embedding.nonempty_of_card_le (by
    simpa using hk.trans (min_le_right _ _))
  obtain ⟨P, hP, hd⟩ := Dev.Prot.exists_opt (OneOut k R) (Dev.Prot.oneOut_total R hR k hk₁)
  obtain ⟨-, i, hi⟩ := OneOfManyCC.hybrid_gain R hR k hk₁ hk P hP μ hμ ν hν hA hB
  set ε : ℝ := (k : ℝ)⁻¹ ^ 2 with hε
  let D : (Fin k → A) → (Fin k → B) → ℝ := fun X Y =>
    (if P.AliceForces (P.hybridLeaves (i.val + 1) X Y) then 1 else 0)
      - (if P.AliceForces (P.hybridLeaves i.val X Y) then 1 else 0)
  have hsum : ε ≤ ∑ XY : (Fin k → A) × (Fin k → B),
      ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) * D XY.1 XY.2 := by
    have : ∀ j, P.hybridProb μ ν j = ∑ XY : (Fin k → A) × (Fin k → B),
        ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) *
          (if P.AliceForces (P.hybridLeaves j XY.1 XY.2) then 1 else 0) := by
      intro j
      unfold Protocol.hybridProb mass
      refine Finset.sum_congr rfl fun XY _ => ?_
      by_cases h : P.AliceForces (P.hybridLeaves j XY.1 XY.2) <;> simp [Set.indicator, h]
    have e := hi
    rw [this, this] at e
    have : ∑ XY : (Fin k → A) × (Fin k → B),
      ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) * D XY.1 XY.2 =
      (∑ XY : (Fin k → A) × (Fin k → B), ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) *
          (if P.AliceForces (P.hybridLeaves (i.val + 1) XY.1 XY.2) then 1 else 0))
      - ∑ XY : (Fin k → A) × (Fin k → B), ((∏ l, μ (XY.1 l)) * ∏ l, ν (XY.2 l)) *
          (if P.AliceForces (P.hybridLeaves i.val XY.1 XY.2) then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun XY _ => ?_
      simp only [D]; ring
    rw [this]; exact e
  obtain ⟨X₀, Y₀, hav⟩ := Dev.Avg.avg_resample μ hμ ν hν i D ε hsum
  let L'' : Set (List Bool) := {w | ∃ j, P.HasIndex w j ∧ j ≠ i} \ Lp P i X₀ Y₀
  have hdisj : Disjoint (Lp P i X₀ Y₀) L'' := Set.disjoint_sdiff_right
  have hunion : Lp P i X₀ Y₀ ∪ L'' = {w | ∃ j, P.HasIndex w j ∧ j ≠ i} := by
    apply Set.union_sdiff_cancel
    rintro w ⟨j, hj, hji, -⟩
    exact ⟨j, hj, hji⟩
  have hsolv := OneOfManyCC.forced_rectangle_solvable R hR k hk₁ hk P hP hd i (Lp P i X₀ Y₀) L''
    hdisj hunion
  refine ⟨_, _, hsolv, ?_⟩
  set A' : Set A := {x | P.AliceForces (Lp P i X₀ Y₀ ∪ {w | P.HasIndex w i ∧ x ∈ P.projS w})}
    with hA'
  set B' : Set B := {y | P.BobForces (L'' ∪ {w | P.HasIndex w i ∧ y ∈ P.projT w})} with hB'
  have hterm : ∀ a b, D (Function.update X₀ i a) (Function.update Y₀ i b) =
      (if a ∈ A' then 1 else 0) - 1 + (if b ∈ B' then 1 else 0) := by
    intro a b
    have h1 : P.AliceForces (P.hybridLeaves (i.val + 1) (Function.update X₀ i a)
        (Function.update Y₀ i b)) ↔ a ∈ A' := by
      rw [hyb_succ]; rfl
    have h2 : P.AliceForces (P.hybridLeaves i.val (Function.update X₀ i a)
        (Function.update Y₀ i b)) ↔ b ∉ B' := by
      have := lemma_5_1 P (P.hybridLeaves i.val (Function.update X₀ i a) (Function.update Y₀ i b))
        (hyb_sub_leaves P _ _ _)
      rw [hyb_zero, compl_eq] at this
      rw [hyb_zero]
      change _ ↔ ¬ P.BobForces _
      unfold Xor' at this
      rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨fun _ => h', fun _ => h⟩
      · exact ⟨fun ha => absurd ha h', fun hnb => absurd h hnb⟩
    simp only [D]
    by_cases ha : a ∈ A' <;> by_cases hb : b ∈ B' <;> simp [h1, h2, ha, hb]
  have hcalc : ∑ a, ∑ b, μ a * ν b * D (Function.update X₀ i a) (Function.update Y₀ i b) =
      mass μ A' + mass ν B' - 1 := by
    have e1 : ∑ a, ∑ b, μ a * ν b * D (Function.update X₀ i a) (Function.update Y₀ i b) =
        ∑ a, ∑ b, (μ a * (if a ∈ A' then 1 else 0) * ν b - μ a * ν b
          + μ a * (ν b * (if b ∈ B' then 1 else 0))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hterm]; ring
    rw [e1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hμ.2, hν.2]
    have m1 : mass μ A' = ∑ a, μ a * (if a ∈ A' then 1 else 0) := by
      unfold mass; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a ∈ A' <;> simp [Set.indicator, h]
    have m2 : mass ν B' = ∑ b, ν b * (if b ∈ B' then 1 else 0) := by
      unfold mass; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a ∈ B' <;> simp [Set.indicator, h]
    rw [m1, m2]; ring
  rw [hcalc] at hav
  linarith

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_lemma_5_2 := @OneOfManyCC.chk_lemma_5_2
