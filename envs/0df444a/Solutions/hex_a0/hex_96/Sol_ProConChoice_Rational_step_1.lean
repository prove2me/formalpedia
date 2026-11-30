-- Prove2me | solution 1 for ProConChoice.Rational.step_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T12:51:04.331606+00:00
-- url     : https://prove2.me/submissions/0cae5c30-ddb5-443c-89dd-6c224c717aa1

import Mathlib
import Definitions.hex_bf.hex_10.Def_ProConChoice_Rational_RandomChoice

open Finset ProConChoice.Rational

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `∑_{T ⊇ S, T ∩ A = ∅} (-1)^{|T|-|S|} = 0` when `A` misses `S` and `|A| < |Sᶜ|`. -/
lemma s1_core (S A : Finset X) (hA : A.card < Sᶜ.card) (hAS : ∀ a ∈ A, a ∉ S) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
      (if (∀ a ∈ A, a ∉ T) then (-1 : ℝ) ^ (T.card - S.card) else 0) = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Finset X, B = Sᶜ \ A := ⟨_, rfl⟩
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    rw [hB] at h
    have := card_le_card (sdiff_eq_empty_iff_subset.1 h)
    omega
  have hdisj : ∀ U ∈ B.powerset, Disjoint S U := by
    intro U hU
    rw [disjoint_left]; intro a haS haU
    have := mem_powerset.1 hU haU
    rw [hB, mem_sdiff, mem_compl] at this
    exact this.1 haS
  have hset : ((univ : Finset X).powerset.filter (fun T => S ⊆ T)).filter
      (fun T => ∀ a ∈ A, a ∉ T) = B.powerset.image (fun U => S ∪ U) := by
    ext T
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hST, hT⟩
      refine ⟨T \ S, ?_, union_sdiff_of_subset hST⟩
      intro a ha
      rw [mem_sdiff] at ha
      rw [hB, mem_sdiff, mem_compl]
      exact ⟨ha.2, fun haA => hT a haA ha.1⟩
    · rintro ⟨U, hU, rfl⟩
      refine ⟨subset_union_left, fun a haA h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact hAS a haA h
      · have := hU h
        rw [hB, mem_sdiff] at this
        exact this.2 haA
  rw [← sum_filter, hset, sum_image]
  · have hpow : ∀ U ∈ B.powerset, (-1 : ℝ) ^ ((S ∪ U).card - S.card) = (-1) ^ U.card := by
      intro U hU
      rw [card_union_eq_card_add_card.2 (hdisj U hU), Nat.add_sub_cancel_left]
    rw [sum_congr rfl hpow]
    have hz := congrArg (fun z : ℤ => (z : ℝ)) (sum_powerset_neg_one_pow_card (x := B))
    push_cast at hz
    rw [hz, if_neg hBne.ne_empty]
  · intro U hU V hV h
    have h' : (S ∪ U) \ S = (S ∪ V) \ S := by simp only at h; rw [h]
    rwa [union_sdiff_cancel_left (hdisj U hU), union_sdiff_cancel_left (hdisj V hV)] at h'

/-- Per `k`-prefix, for `x ∈ S` with `|Sᶜ| = k`: `∑_{T ⊇ S} (-1)^{|T|-|S|} [top(T,π) = x] = 0`. -/
lemma s1_alt {k : ℕ} (π : Fin k ↪ X) (S : Finset X) (hSc : Sᶜ.card = k) (x : X) (hx : x ∈ S) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
      (if TopAlong π T x then (-1 : ℝ) ^ (T.card - S.card) else 0) = 0 := by
  by_cases hxπ : ∃ i, π i = x
  · obtain ⟨i, hi⟩ := hxπ
    obtain ⟨A, hA⟩ : ∃ A : Finset X,
        A = ((univ : Finset (Fin k)).filter (fun j => j < i)).image π := ⟨_, rfl⟩
    have hP : ∀ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
        TopAlong π T x ↔ ∀ a ∈ A, a ∉ T := by
      intro T hT
      have hST : S ⊆ T := (mem_filter.1 hT).2
      constructor
      · rintro ⟨i', hi', _, hbefore⟩ a ha
        rw [hA, mem_image] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        simp only [mem_filter, mem_univ, true_and] at hj
        have : i' = i := π.injective (hi'.trans hi.symm)
        exact hbefore j (this ▸ hj)
      · intro h
        exact ⟨i, hi, hST hx, fun j hj => h (π j) (hA ▸ mem_image.2 ⟨j, by simp [hj], rfl⟩)⟩
    by_cases hAS : ∀ a ∈ A, a ∉ S
    · have hAcard : A.card < Sᶜ.card := by
        rw [hSc]
        have := i.pos
        calc A.card ≤ ((univ : Finset (Fin k)).filter (fun j => j < i)).card := hA ▸ card_image_le
          _ ≤ ((univ : Finset (Fin k)).erase i).card :=
            card_le_card (fun j hj => by
              simp only [mem_filter, mem_univ, true_and] at hj
              exact mem_erase.2 ⟨ne_of_lt hj, mem_univ _⟩)
          _ < k := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      exact (sum_congr rfl fun T hT => if_congr (hP T hT) rfl rfl).trans (s1_core S A hAcard hAS)
    · push Not at hAS
      obtain ⟨a, haA, haS⟩ := hAS
      refine sum_eq_zero fun T hT => if_neg fun h => ?_
      exact (hP T hT).1 h a haA ((mem_filter.1 hT).2 haS)
  · push Not at hxπ
    refine sum_eq_zero fun T _ => if_neg ?_
    rintro ⟨i, hi, _, _⟩
    exact hxπ i hi

omit [Fintype X] [DecidableEq X] in
/-- A `(k+1)`-prefix has top `x ∈ S` iff its first `k` entries do, or they avoid `S` and the last
entry is `x`. -/
lemma s1_top_split {k : ℕ} (π' : Fin (k + 1) ↪ X) (S : Finset X) (x : X) (hx : x ∈ S) :
    TopAlong π' S x ↔ TopAlong (Fin.castSuccEmb.trans π') S x ∨
      ((∀ i : Fin k, π' (Fin.castSucc i) ∉ S) ∧ π' (Fin.last k) = x) := by
  constructor
  · rintro ⟨i, hi, hxS, hbefore⟩
    by_cases hl : i = Fin.last k
    · right
      subst hl
      exact ⟨fun j => hbefore _ (Fin.castSucc_lt_last j), hi⟩
    · left
      obtain ⟨i'', rfl⟩ := Fin.exists_castSucc_eq.2 hl
      refine ⟨i'', by simpa using hi, hxS, fun j hj => ?_⟩
      have := hbefore (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.2 hj)
      simpa using this
  · rintro (⟨i'', hi, hxS, hbefore⟩ | ⟨hav, hl⟩)
    · refine ⟨Fin.castSucc i'', by simpa using hi, hxS, fun j hj => ?_⟩
      have hjk : (j : ℕ) < k := by
        have h1 := Fin.lt_def.1 hj
        have h2 := i''.isLt
        simp only [Fin.val_castSucc] at h1
        omega
      have hj' : j = Fin.castSucc ⟨j, hjk⟩ := Fin.ext rfl
      have := hbefore ⟨j, hjk⟩ (by
        rw [Fin.lt_def]; have h1 := Fin.lt_def.1 hj; simp only [Fin.val_castSucc] at h1; exact h1)
      rw [hj']
      simpa using this
    · refine ⟨Fin.last k, hl, hx, fun j hj => ?_⟩
      have hjk : (j : ℕ) < k := by
        have h1 := Fin.lt_def.1 hj
        simp only [Fin.val_last] at h1
        exact h1
      have hj' : j = Fin.castSucc ⟨j, hjk⟩ := Fin.ext rfl
      rw [hj']
      exact hav _

/-- Refinement (14) moves a sum over `k`-prefixes to their `(k+1)`-extensions. -/
lemma s1_refine {k : ℕ} (lam : (Fin k ↪ X) → ℝ) (lam' : (Fin (k + 1) ↪ X) → ℝ)
    (href : Refines k lam lam') (P : (Fin k ↪ X) → Prop) [DecidablePred P] :
    ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter P, lam π =
      ∑ π' ∈ (univ : Finset (Fin (k + 1) ↪ X)).filter
        (fun π' => P (Fin.castSuccEmb.trans π')), lam' π' := by
  have hfib : ∀ π : Fin k ↪ X, lam π = ∑ π' ∈ (univ : Finset (Fin (k + 1) ↪ X)).filter
      (fun π' => Fin.castSuccEmb.trans π' = π), lam' π' := by
    intro π
    rw [href π]
    refine sum_congr ?_ fun _ _ => rfl
    ext π'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; ext i; simpa using h i
    · intro h i; rw [← h]; simp
  rw [sum_congr rfl (fun π _ => hfib π),
    ← sum_fiberwise ((univ : Finset (Fin (k + 1) ↪ X)).filter
      (fun π' => P (Fin.castSuccEmb.trans π'))) (fun π' => Fin.castSuccEmb.trans π') lam',
    sum_filter]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with hP
  · refine sum_congr ?_ fun _ _ => rfl
    ext π'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ hP, h⟩
    · rintro ⟨_, h⟩; exact h
  · symm
    refine sum_eq_zero fun π' hπ' => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ'
    exact absurd (hπ'.2 ▸ hπ'.1) hP

end

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → Finset X → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℝ) (lam' : (Fin (k + 1) ↪ X) → ℝ)
    (hrep : Represents k lam p) (href : Refines k lam lam')
    (S : Finset X) (hS : S.card + k = Fintype.card X)
    (hCS : ∀ x ∈ S, ∑ π' ∈ (Finset.univ : Finset (Fin (k + 1) ↪ X)).filter
        (fun π' => (∀ i : Fin k, π' (Fin.castSucc i) ∉ S) ∧ π' (Fin.last k) = x), lam' π'
          = mobiusQ p x S) :
    ∀ x ∈ S, p x S =
      ∑ π' ∈ (Finset.univ : Finset (Fin (k + 1) ↪ X)).filter (fun π' => TopAlong π' S x),
        lam' π' := by
  intro x hx
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset X),
      F = (univ : Finset X).powerset.filter (fun T => S ⊆ T) := ⟨_, rfl⟩
  have hSc : Sᶜ.card = k := by rw [card_compl]; omega
  have hSF : S ∈ F := by simp [hF]
  have hq : mobiusQ p x S = ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) * p x T := by
    unfold mobiusQ; rw [insert_eq_of_mem hx, hF]
  have hsplit : ∀ T ∈ F, p x T =
      (∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π) +
      (if T = S then p x S -
        ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π S x), lam π else 0) := by
    intro T hT
    by_cases hTS : T = S
    · subst hTS; simp
    · rw [if_neg hTS, add_zero]
      have hST : S ⊆ T := by rw [hF] at hT; exact (mem_filter.1 hT).2
      have hlt : S.card < T.card := card_lt_card (lt_of_le_of_ne hST (Ne.symm hTS))
      exact hrep T (by omega) x (hST hx)
  have hzero : ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
      ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π = 0 := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun π _ => ?_
    have h := s1_alt π S hSc x hx
    rw [← hF] at h
    calc ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) * (if TopAlong π T x then lam π else 0)
        = (∑ T ∈ F, if TopAlong π T x then (-1 : ℝ) ^ (T.card - S.card) else 0) * lam π := by
          rw [sum_mul]; refine sum_congr rfl fun T _ => ?_; split_ifs <;> ring
      _ = 0 := by rw [h, zero_mul]
  -- `p(x,S) = q(x,S) + ∑_{top(S,π) = x} λₖ(π)`
  have hpx : p x S = mobiusQ p x S +
      ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π S x), lam π := by
    rw [hq, sum_congr rfl (fun T hT => by rw [hsplit T hT])]
    simp_rw [mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' F S, if_pos hSF, Nat.sub_self, pow_zero, one_mul, hzero]
    ring
  rw [hpx, ← hCS x hx, s1_refine lam lam' href (fun π => TopAlong π S x)]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun π' _ => ?_
  have hsp := s1_top_split π' S x hx
  by_cases h1 : TopAlong (Fin.castSuccEmb.trans π') S x
  · have h2 : ¬ ((∀ i : Fin k, π' (Fin.castSucc i) ∉ S) ∧ π' (Fin.last k) = x) := by
      rintro ⟨hav, _⟩
      obtain ⟨i, hi, hxS, _⟩ := h1
      have : π' (Fin.castSucc i) = x := by simpa using hi
      exact hav i (this ▸ hxS)
    rw [if_neg h2, if_pos h1, if_pos (hsp.2 (Or.inl h1))]; ring
  · by_cases h2 : (∀ i : Fin k, π' (Fin.castSucc i) ∉ S) ∧ π' (Fin.last k) = x
    · rw [if_pos h2, if_neg h1, if_pos (hsp.2 (Or.inr h2))]; ring
    · rw [if_neg h2, if_neg h1, if_neg (fun h => (hsp.1 h).elim h1 h2)]; ring
