-- Prove2me | solution 1 for ProConChoice.Rational.step_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T12:36:57.71721+00:00
-- url     : https://prove2.me/submissions/12248891-f877-4809-a790-d0ec4cbe5863

import Mathlib
import Definitions.hex_bf.hex_10.Def_ProConChoice_Rational_RandomChoice

open Finset ProConChoice.Rational

section
variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

omit [Fintype X] [DecidableEq X] in
/-- The top of `T` along a prefix is unique. -/
lemma s2_top_unique (π : Fin k ↪ X) (T : Finset X) {x x' : X}
    (hx : TopAlong π T x) (hx' : TopAlong π T x') : x = x' := by
  obtain ⟨i, rfl, hiT, hi⟩ := hx
  obtain ⟨i', rfl, hiT', hi'⟩ := hx'
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd hiT (hi' i h)
  · rw [h]
  · exact absurd hiT' (hi i' h)

omit [Fintype X] in
lemma s2_sum_top (π : Fin k ↪ X) (S T : Finset X) (c : ℝ) :
    ∑ x ∈ S, (if TopAlong π T x then c else 0) =
      if (∃ x ∈ S, TopAlong π T x) then c else 0 := by
  split_ifs with h
  · obtain ⟨x0, hx0S, hx0⟩ := h
    rw [sum_eq_single_of_mem x0 hx0S
      (fun x _ hne => if_neg (fun hx => hne (s2_top_unique π T hx hx0))), if_pos hx0]
  · exact sum_eq_zero fun x hx => if_neg fun h' => h ⟨x, hx, h'⟩

/-- `∑_{x ∈ S} ∑_{π : top(T,π) = x} λ π = ∑_{π : top(T,π) ∈ S} λ π`. -/
lemma s2_regroup (lam : (Fin k ↪ X) → ℝ) (S T : Finset X) :
    ∑ x ∈ S, ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π =
      ∑ π : Fin k ↪ X, if (∃ x ∈ S, TopAlong π T x) then lam π else 0 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun π _ => s2_sum_top π S T (lam π)

omit [Fintype X] [DecidableEq X] in
/-- With `i0` the first position of `π` in `S` and `S ⊆ T`: the top of `T` lies in `S` iff
no earlier entry of `π` lies in `T`. -/
lemma s2_hit_iff (π : Fin k ↪ X) (S T : Finset X) (hST : S ⊆ T) (i0 : Fin k)
    (hi0 : π i0 ∈ S) (hmin : ∀ j, π j ∈ S → i0 ≤ j) :
    (∃ x ∈ S, TopAlong π T x) ↔ ∀ j, j < i0 → π j ∉ T := by
  constructor
  · rintro ⟨x, hxS, i, rfl, _, hi⟩ j hj
    exact hi j (lt_of_lt_of_le hj (hmin i hxS))
  · intro h
    exact ⟨π i0, hi0, i0, rfl, hST hi0, h⟩

omit [Fintype X] in
lemma s2_hit_self (π : Fin k ↪ X) (S : Finset X) :
    (∃ x ∈ S, TopAlong π S x) ↔ ¬ ∀ i, π i ∉ S := by
  constructor
  · rintro ⟨x, hxS, i, rfl, _, _⟩ h
    exact h i hxS
  · intro h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hI : ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).Nonempty := ⟨i, by simp [hi]⟩
    have hi0 : π (((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).min' hI) ∈ S := by
      simpa using ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).min'_mem hI
    have hmin : ∀ j, π j ∈ S → ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).min' hI ≤ j :=
      fun j hj => min'_le _ j (by simp [hj])
    exact (s2_hit_iff π S S subset_rfl _ hi0 hmin).2
      (fun j hj hjS => absurd (hmin j hjS) (not_le.2 hj))

/-- Per prefix: `∑_{T ⊇ S} (-1)^{|T|-|S|} [top(T,π) ∈ S] = 0` when `|Sᶜ| = k`. -/
lemma s2_alt (π : Fin k ↪ X) (S : Finset X) (hSc : Sᶜ.card = k) :
    ∑ T ∈ (univ : Finset X).powerset.filter (fun T => S ⊆ T),
      (if (∃ x ∈ S, TopAlong π T x) then (-1 : ℝ) ^ (T.card - S.card) else 0) = 0 := by
  by_cases hm : ∃ i, π i ∈ S
  · obtain ⟨i, hi⟩ := hm
    have hI : ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).Nonempty := ⟨i, by simp [hi]⟩
    obtain ⟨i0, hi0def⟩ : ∃ i0, i0 = ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).min' hI :=
      ⟨_, rfl⟩
    have hi0 : π i0 ∈ S := by
      rw [hi0def]; simpa using ((univ : Finset (Fin k)).filter (fun i => π i ∈ S)).min'_mem hI
    have hmin : ∀ j, π j ∈ S → i0 ≤ j := fun j hj => hi0def ▸ min'_le _ j (by simp [hj])
    obtain ⟨A, hA⟩ : ∃ A : Finset X,
        A = ((univ : Finset (Fin k)).filter (fun j => j < i0)).image π := ⟨_, rfl⟩
    have hAcard : A.card < k := by
      have := i0.pos
      calc A.card ≤ ((univ : Finset (Fin k)).filter (fun j => j < i0)).card := hA ▸ card_image_le
        _ ≤ ((univ : Finset (Fin k)).erase i0).card :=
          card_le_card (fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj
            exact mem_erase.2 ⟨ne_of_lt hj, mem_univ _⟩)
        _ < k := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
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
        (fun T => ∃ x ∈ S, TopAlong π T x) = B.powerset.image (fun U => S ∪ U) := by
      ext T
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image]
      constructor
      · rintro ⟨hST, hhit⟩
        rw [s2_hit_iff π S T hST i0 hi0 hmin] at hhit
        refine ⟨T \ S, ?_, union_sdiff_of_subset hST⟩
        intro a ha
        rw [mem_sdiff] at ha
        rw [hB, mem_sdiff, mem_compl]
        refine ⟨ha.2, fun haA => ?_⟩
        rw [hA, mem_image] at haA
        obtain ⟨j, hj, rfl⟩ := haA
        simp only [mem_filter, mem_univ, true_and] at hj
        exact hhit j hj ha.1
      · rintro ⟨U, hU, rfl⟩
        have hST : S ⊆ S ∪ U := subset_union_left
        refine ⟨hST, (s2_hit_iff π S _ hST i0 hi0 hmin).2 fun j hj h => ?_⟩
        rcases mem_union.1 h with h | h
        · exact absurd (hmin j h) (not_le.2 hj)
        · have := hU h
          rw [hB, mem_sdiff] at this
          exact this.2 (hA ▸ mem_image.2 ⟨j, by simp [hj], rfl⟩)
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
  · push Not at hm
    refine sum_eq_zero fun T _ => if_neg ?_
    rintro ⟨x, hxS, i, rfl, _, _⟩
    exact hm i hxS

end

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → Finset X → ℝ) (hp : IsRCF p) (k : ℕ) (hk : 1 ≤ k) (hkn : k < Fintype.card X)
    (lam : (Fin k ↪ X) → ℝ) (hrep : Represents k lam p)
    (S : Finset X) (hS : S.card + k = Fintype.card X) :
    ∑ x ∈ S, mobiusQ p x S =
      ∑ π ∈ (Finset.univ : Finset (Fin k ↪ X)).filter (fun π => ∀ i, π i ∉ S), lam π := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset X), F = (univ : Finset X).powerset.filter (fun T => S ⊆ T) :=
    ⟨_, rfl⟩
  have hSc : Sᶜ.card = k := by rw [card_compl]; omega
  have hSF : S ∈ F := by simp [hF]
  have hSne : S.Nonempty := card_pos.mp (by omega)
  -- `r x T`: the represented value of `p x T`
  have hq : ∀ x ∈ S, mobiusQ p x S = ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) * p x T := by
    intro x hx; unfold mobiusQ; rw [insert_eq_of_mem hx, hF]
  have hsplit : ∀ x ∈ S, ∀ T ∈ F, p x T =
      (∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π) +
      (if T = S then p x S -
        ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π S x), lam π else 0) := by
    intro x hx T hT
    by_cases hTS : T = S
    · subst hTS; simp
    · rw [if_neg hTS, add_zero]
      have hST : S ⊆ T := by rw [hF] at hT; exact (mem_filter.1 hT).2
      have hlt : S.card < T.card := card_lt_card (lt_of_le_of_ne hST (Ne.symm hTS))
      exact hrep T (by omega) x (hST hx)
  have hrow : ∀ x ∈ S, mobiusQ p x S =
      ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
        ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π +
      (p x S - ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π S x), lam π) := by
    intro x hx
    rw [hq x hx, sum_congr rfl (fun T hT => by rw [hsplit x hx T hT])]
    simp_rw [mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' F S, if_pos hSF, Nat.sub_self, pow_zero, one_mul]
  -- the represented part vanishes
  have hzero : ∑ x ∈ S, ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
      ∑ π ∈ (univ : Finset (Fin k ↪ X)).filter (fun π => TopAlong π T x), lam π = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, s2_regroup lam S, mul_sum]
    rw [sum_comm]
    have : ∀ π : Fin k ↪ X, ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
        (if (∃ x ∈ S, TopAlong π T x) then lam π else 0) = 0 := by
      intro π
      have h := s2_alt π S hSc
      rw [← hF] at h
      calc ∑ T ∈ F, (-1 : ℝ) ^ (T.card - S.card) *
            (if (∃ x ∈ S, TopAlong π T x) then lam π else 0)
          = (∑ T ∈ F, (if (∃ x ∈ S, TopAlong π T x) then (-1 : ℝ) ^ (T.card - S.card) else 0))
              * lam π := by
            rw [sum_mul]; refine sum_congr rfl fun T _ => ?_; split_ifs <;> ring
        _ = 0 := by rw [h, zero_mul]
    exact sum_eq_zero fun π _ => this π
  -- total weight is one
  have htot : ∑ π : Fin k ↪ X, lam π = 1 := by
    have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have h1 := (hp univ univ_nonempty).2
    rw [sum_congr rfl (fun x _ => hrep univ (by rw [card_univ]; omega) x (mem_univ x)),
      s2_regroup] at h1
    rw [← h1]
    refine sum_congr rfl fun π _ => (if_pos ⟨π ⟨0, by omega⟩, mem_univ _, ⟨0, by omega⟩, rfl,
      mem_univ _, fun j hj => (Nat.not_lt_zero _ hj).elim⟩).symm
  have hsplit2 : ∀ π : Fin k ↪ X, lam π =
      (if (∃ x ∈ S, TopAlong π S x) then lam π else 0) +
      (if (∀ i, π i ∉ S) then lam π else 0) := by
    intro π
    by_cases h : ∀ i, π i ∉ S
    · rw [if_neg (fun h' => (s2_hit_self π S).1 h' h), if_pos h, zero_add]
    · rw [if_pos ((s2_hit_self π S).2 h), if_neg h, add_zero]
  rw [sum_congr rfl hrow, sum_add_distrib, hzero, sum_sub_distrib, (hp S hSne).2, s2_regroup,
    sum_filter]
  have := sum_congr rfl (fun π (_ : π ∈ (univ : Finset (Fin k ↪ X))) => hsplit2 π)
  rw [sum_add_distrib, htot] at this
  linarith
