-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_end_phase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:18.305441+00:00
-- url     : https://prove2.me/submissions/05c9324b-bbb6-43fb-a586-0c651688fd4a

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_endphase
open FluidGreedyMatching.CliqueBomb

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mem_activeNeighbors (G : SimpleGraph V) (U : Finset V) (v w : V) :
    w ∈ activeNeighbors G U v ↔ w ∈ U ∧ G.Adj v w := by
  unfold activeNeighbors; simp [Finset.mem_filter]

theorem step_support (G : SimpleGraph V) (S S' : RunState V)
    (h : stepLaw G none S S' ≠ 0) :
    (S.1 = ∅ ∧ S' = S) ∨ ∃ v ∈ S.1,
      (activeNeighbors G S.1 v = ∅ ∧ S' = (S.1.erase v, S.2)) ∨
      ∃ w ∈ activeNeighbors G S.1 v, S' = ((S.1.erase v).erase w, insert s(v, w) S.2) := by
  rw [← PMF.mem_support_iff] at h
  unfold stepLaw at h
  by_cases hU : S.1.Nonempty
  · rw [dif_pos hU, PMF.mem_support_bind_iff] at h
    obtain ⟨v, hv, h⟩ := h
    rw [PMF.mem_support_uniformOfFinset_iff] at hv
    right
    refine ⟨v, hv, ?_⟩
    dsimp only at h
    by_cases hN : (activeNeighbors G S.1 v).Nonempty
    · rw [dif_pos hN, PMF.mem_support_map_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      rw [PMF.mem_support_uniformOfFinset_iff] at hw
      exact Or.inr ⟨w, hw, rfl⟩
    · rw [dif_neg hN, PMF.mem_support_pure_iff] at h
      exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hN, h⟩
  · rw [dif_neg hU, PMF.mem_support_pure_iff] at h
    exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp hU, h⟩

theorem iterLaw_succ_ne {α : Type} (step : α → PMF α) (x y : α) (s : ℕ)
    (h : iterLaw step x (s + 1) y ≠ 0) : ∃ z, iterLaw step x s z ≠ 0 ∧ step z y ≠ 0 := by
  rw [← PMF.mem_support_iff] at h
  simp only [iterLaw] at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨z, hz, hy⟩ := h
  exact ⟨z, (PMF.mem_support_iff _ _).mp hz, (PMF.mem_support_iff _ _).mp hy⟩

theorem iterLaw_zero_ne {α : Type} (step : α → PMF α) (x y : α)
    (h : iterLaw step x 0 y ≠ 0) : y = x := by
  rw [← PMF.mem_support_iff] at h
  simp only [iterLaw] at h
  simpa using h

theorem terminates (G : SimpleGraph V) (S S' : RunState V) (s : ℕ)
    (h : iterLaw (stepLaw G none) S s S' ≠ 0) : S'.1 = ∅ ∨ S'.1.card + s ≤ S.1.card := by
  induction s generalizing S' with
  | zero => right; rw [iterLaw_zero_ne _ _ _ h]; simp
  | succ s ih =>
    obtain ⟨Z, hZ, hst⟩ := iterLaw_succ_ne _ _ _ _ h
    rcases step_support G Z S' hst with ⟨h1, rfl⟩ | ⟨v, hv, ⟨_, rfl⟩ | ⟨w, hw, rfl⟩⟩
    · exact Or.inl h1
    · rcases ih Z hZ with h2 | h2
      · rw [h2] at hv; simp at hv
      · right; have := Finset.card_erase_of_mem hv
        have h3 : 0 < Z.1.card := Finset.card_pos.mpr ⟨v, hv⟩
        simp only; omega
    · rcases ih Z hZ with h2 | h2
      · rw [h2] at hv; simp at hv
      · right
        have h4 := Finset.card_erase_of_mem hv
        have h5 := Finset.card_erase_le (s := Z.1.erase v) (a := w)
        have h3 : 0 < Z.1.card := Finset.card_pos.mpr ⟨v, hv⟩
        simp only; omega


def IsHub {n m : ℕ} (x : BombVertex n m) : Prop :=
  ∃ i : Fin n, x = Sum.inl ((0 : Fin 4), i) ∨ x = Sum.inl ((1 : Fin 4), i)

theorem bomb_edge_class (σ : ℝ) (κ : Bool) (n : ℕ) (e : Sym2 (BombVertex n (satellites σ n)))
    (he : e ∈ (doubleBomb σ κ n).edgeSet) :
    (∃ x ∈ e, IsHub x) ∨ ∃ j, e = s(Sum.inr ((0 : Fin 2), j), Sum.inr ((1 : Fin 2), j)) := by
  induction e using Sym2.ind with
  | _ v w =>
  rw [SimpleGraph.mem_edgeSet] at he
  by_cases hv : IsHub v
  · exact Or.inl ⟨v, Sym2.mem_mk_left _ _, hv⟩
  by_cases hw : IsHub w
  · exact Or.inl ⟨w, Sym2.mem_mk_right _ _, hw⟩
  right
  unfold IsHub at hv hw
  push Not at hv hw
  rcases v with ⟨c, i⟩ | ⟨c, i⟩ <;> rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · have h1 := hv i; have h2 := hw j
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h1 h2
    exfalso; grind
  · have h1 := hv i
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h1
    exfalso; grind
  · have h2 := hw j
    simp only [doubleBomb, bombEdge, ne_eq, Sum.inl.injEq, Prod.mk.injEq] at he h2
    exfalso; grind
  · simp only [doubleBomb, bombEdge, ne_eq] at he
    rcases he with ⟨_, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, Sym2.eq_swap⟩

theorem bomb_pair_unique (σ : ℝ) (κ : Bool) (n : ℕ) (e : Sym2 (BombVertex n (satellites σ n)))
    (he : e ∈ (doubleBomb σ κ n).edgeSet) (a b : Fin 2) (j j' : Fin (satellites σ n))
    (h1 : Sum.inr (a, j) ∈ e) (h2 : Sum.inr (b, j') ∈ e) : j = j' := by
  by_cases hne : (Sum.inr (a, j) : BombVertex n (satellites σ n)) = Sum.inr (b, j')
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at hne; exact hne.2
  have := (Sym2.mem_and_mem_iff hne).mp ⟨h1, h2⟩
  subst this
  rw [SimpleGraph.mem_edgeSet] at he
  simp only [doubleBomb, bombEdge, ne_eq] at he
  rcases he with ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · exact h
  · exact h.symm

theorem bomb_pair_adj (σ : ℝ) (κ : Bool) (n : ℕ) (j : Fin (satellites σ n)) :
    (doubleBomb σ κ n).Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)) := by
  simp [doubleBomb, bombEdge]


def PInv {n m : ℕ} (G : SimpleGraph (BombVertex n m)) (S S' : RunState (BombVertex n m)) : Prop :=
  S'.1 ⊆ S.1 ∧ S.2 ⊆ S'.2 ∧
  (∀ e ∈ S'.2, e ∉ S.2 → e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S.1 ∧ x ∉ S'.1) ∧
  (∀ e ∈ S'.2, ∀ e' ∈ S'.2, e ∉ S.2 → e' ∉ S.2 → ∀ x, x ∈ e → x ∈ e' → e = e') ∧
  (∀ j : Fin m, (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ S.1 →
    (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ S.1 →
    ((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ S'.1 ∧
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ S'.1) ∨
    ∃ e ∈ S'.2, e ∉ S.2 ∧ ((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ e ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ e))

theorem pinv_refl {n m : ℕ} (G : SimpleGraph (BombVertex n m)) (S : RunState (BombVertex n m)) :
    PInv G S S := by
  refine ⟨subset_rfl, subset_rfl, fun e he h => absurd he h, fun e he _ _ h => absurd he h, ?_⟩
  intro j h0 h1; exact Or.inl ⟨h0, h1⟩

theorem pinv_step {n m : ℕ} (G : SimpleGraph (BombVertex n m))
    (hpair : ∀ j : Fin m, G.Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)))
    (S Z S' : RunState (BombVertex n m)) (H0 : ∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1)
    (hI : PInv G S Z) (hst : stepLaw G none Z S' ≠ 0) : PInv G S S' := by
  obtain ⟨hsub, hsub2, hc, hd, he⟩ := hI
  rcases step_support G Z S' hst with ⟨_, rfl⟩ | ⟨v, hv, ⟨hN, rfl⟩ | ⟨w, hw, rfl⟩⟩
  · exact ⟨hsub, hsub2, hc, hd, he⟩
  · refine ⟨(Finset.erase_subset _ _).trans hsub, hsub2, ?_, hd, ?_⟩
    · intro e h1 h2
      obtain ⟨h3, h4⟩ := hc e h1 h2
      exact ⟨h3, fun x hx => ⟨(h4 x hx).1, fun hx' => (h4 x hx).2 (Finset.mem_of_mem_erase hx')⟩⟩
    · intro j h0 h1
      rcases he j h0 h1 with ⟨h2, h3⟩ | h2
      · left
        have hv0 : v ≠ Sum.inr ((0 : Fin 2), j) := by
          rintro rfl
          have : Sum.inr ((1 : Fin 2), j) ∈ activeNeighbors G Z.1 (Sum.inr ((0 : Fin 2), j)) :=
            (mem_activeNeighbors _ _ _ _).2 ⟨h3, hpair j⟩
          rw [hN] at this; simp at this
        have hv1 : v ≠ Sum.inr ((1 : Fin 2), j) := by
          rintro rfl
          have : Sum.inr ((0 : Fin 2), j) ∈ activeNeighbors G Z.1 (Sum.inr ((1 : Fin 2), j)) :=
            (mem_activeNeighbors _ _ _ _).2 ⟨h2, (hpair j).symm⟩
          rw [hN] at this; simp at this
        exact ⟨Finset.mem_erase.2 ⟨hv0.symm, h2⟩, Finset.mem_erase.2 ⟨hv1.symm, h3⟩⟩
      · exact Or.inr h2
  · rw [mem_activeNeighbors] at hw
    obtain ⟨hwZ, hadj⟩ := hw
    have hvS : v ∈ S.1 := hsub hv
    have hwS : w ∈ S.1 := hsub hwZ
    have hnew : s(v, w) ∉ S.2 := fun h => H0 _ h v (Sym2.mem_mk_left _ _) hvS
    have hsub' : (Z.1.erase v).erase w ⊆ Z.1 :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    refine ⟨hsub'.trans hsub, hsub2.trans (Finset.subset_insert _ _), ?_, ?_, ?_⟩
    · intro e h1 h2
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · refine ⟨(SimpleGraph.mem_edgeSet _).2 hadj, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ⟨hvS, fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl⟩
        · exact ⟨hwS, fun h => (Finset.mem_erase.1 h).1 rfl⟩
      · obtain ⟨h3, h4⟩ := hc e h1 h2
        exact ⟨h3, fun x hx => ⟨(h4 x hx).1, fun hx' => (h4 x hx).2 (hsub' hx')⟩⟩
    · have key : ∀ e ∈ Z.2, e ∉ S.2 → ∀ x, x ∈ s(v, w) → x ∈ e → False := by
        intro e h1 h2 x hx hxe
        have := ((hc e h1 h2).2 x hxe).2
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact this hv
        · exact this hwZ
      intro e h1 e' h1' h2 h2' x hx hx'
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h1' with rfl | h1'
      · rfl
      · exact (key e' h1' h2' x hx hx').elim
      · exact (key e h1 h2 x hx' hx).elim
      · exact hd e h1 e' h1' h2 h2' x hx hx'
    · intro j h0 h1
      rcases he j h0 h1 with ⟨h2, h3⟩ | ⟨e, h4, h5, h6⟩
      · by_cases hcov : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ s(v, w) ∨
            (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ s(v, w)
        · exact Or.inr ⟨s(v, w), Finset.mem_insert_self _ _, hnew, hcov⟩
        · left
          push Not at hcov
          obtain ⟨hc0, hc1⟩ := hcov
          rw [Sym2.mem_iff] at hc0 hc1
          push Not at hc0 hc1
          exact ⟨Finset.mem_erase.2 ⟨hc0.2, Finset.mem_erase.2 ⟨hc0.1, h2⟩⟩,
            Finset.mem_erase.2 ⟨hc1.2, Finset.mem_erase.2 ⟨hc1.1, h3⟩⟩⟩
      · exact Or.inr ⟨e, Finset.mem_insert_of_mem h4, h5, h6⟩

theorem pinv_iter {n m : ℕ} (G : SimpleGraph (BombVertex n m))
    (hpair : ∀ j : Fin m, G.Adj (Sum.inr ((0 : Fin 2), j)) (Sum.inr ((1 : Fin 2), j)))
    (S : RunState (BombVertex n m)) (H0 : ∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) :
    ∀ (s : ℕ) (S' : RunState (BombVertex n m)), iterLaw (stepLaw G none) S s S' ≠ 0 →
      PInv G S S' := by
  intro s
  induction s with
  | zero => intro S' h; rw [iterLaw_zero_ne _ _ _ h]; exact pinv_refl G S
  | succ s ih =>
    intro S' h
    obtain ⟨Z, hZ, hst⟩ := iterLaw_succ_ne _ _ _ _ h
    exact pinv_step G hpair S Z S' H0 (ih Z hZ) hst


theorem count_final (σ : ℝ) (κ : Bool) (n : ℕ) (S S' : RunState (BombVertex n (satellites σ n)))
    (hI : PInv (doubleBomb σ κ n) S S') (hend : S'.1 = ∅) :
    |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
      (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1 := by
  classical
  obtain ⟨_, hsub2, hc, hd, he⟩ := hI
  set New := S'.2 \ S.2 with hNew
  have hcard : New.card + S.2.card = S'.2.card := Finset.card_sdiff_add_card_eq_card hsub2
  have memNew : ∀ e, e ∈ New ↔ e ∈ S'.2 ∧ e ∉ S.2 := fun e => Finset.mem_sdiff
  set J := Finset.univ.filter (fun j : Fin (satellites σ n) =>
    (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ S.1 ∧
    (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ S.1) with hJ
  have hJcard : pairCount S.1 true true = J.card := by
    unfold pairCount; rw [hJ]; congr 1; ext j; simp
  set A := Finset.univ.filter (fun i : Fin n =>
    (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ S.1) with hA
  set B := Finset.univ.filter (fun i : Fin n =>
    (Sum.inl ((1 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ S.1) with hB
  have hAcard : hubClassCount S.1 0 = A.card := by
    unfold hubClassCount; rw [hA]
  have hBcard : hubClassCount S.1 1 = B.card := by
    unfold hubClassCount; rw [hB]
  -- lower bound
  have hlow : J.card ≤ New.card := by
    have hcov : ∀ j ∈ J, ∃ e ∈ New, (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e := by
      intro j hj
      rw [hJ, Finset.mem_filter] at hj
      rcases he j hj.2.1 hj.2.2 with ⟨h1, _⟩ | ⟨e, h1, h2, h3⟩
      · rw [hend] at h1; simp at h1
      · exact ⟨e, (memNew e).2 ⟨h1, h2⟩, h3⟩
    let f : Fin (satellites σ n) → Sym2 (BombVertex n (satellites σ n)) := fun j =>
      if h : ∃ e ∈ New, (Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ e then h.choose
      else s(Sum.inr ((0 : Fin 2), j), Sum.inr ((0 : Fin 2), j))
    have hf : ∀ j ∈ J, f j ∈ New ∧ ((Sum.inr ((0 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ f j ∨
        (Sum.inr ((1 : Fin 2), j) : BombVertex n (satellites σ n)) ∈ f j) := by
      intro j hj
      have h := hcov j hj
      simp only [f, dif_pos h]
      exact h.choose_spec
    refine Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1) ?_
    intro j hj j' hj' hjj
    obtain ⟨h1, h2⟩ := hf j hj
    obtain ⟨h1', h2'⟩ := hf j' hj'
    have hedge : f j ∈ (doubleBomb σ κ n).edgeSet := (hc _ ((memNew _).1 h1).1 ((memNew _).1 h1).2).1
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (Sum.inr (a, j) : BombVertex n (satellites σ n)) ∈ f j := by
      rcases h2 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (Sum.inr (b, j') : BombVertex n (satellites σ n)) ∈ f j := by
      rw [hjj]
      rcases h2' with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    exact bomb_pair_unique σ κ n _ hedge a b j j' ha hb
  -- upper bound
  have hup : New.card ≤ A.card + B.card + J.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := New) (fun e => ∃ x ∈ e, IsHub x)
    have hhub : (New.filter (fun e => ∃ x ∈ e, IsHub x)).card ≤ A.card + B.card := by
      have hsub : New.filter (fun e => ∃ x ∈ e, IsHub x) ⊆
          A.biUnion (fun i => New.filter (fun e =>
            (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ e)) ∪
          B.biUnion (fun i => New.filter (fun e =>
            (Sum.inl ((1 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ e)) := by
        intro e he'
        rw [Finset.mem_filter] at he'
        obtain ⟨heN, x, hx, i, hxi⟩ := he'
        have hxS := ((hc e ((memNew e).1 heN).1 ((memNew e).1 heN).2).2 x hx).1
        rcases hxi with rfl | rfl
        · apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          exact ⟨i, by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxS⟩,
            Finset.mem_filter.2 ⟨heN, hx⟩⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨i, by rw [hB, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxS⟩,
            Finset.mem_filter.2 ⟨heN, hx⟩⟩
      have hone : ∀ x : BombVertex n (satellites σ n),
          (New.filter (fun e => x ∈ e)).card ≤ 1 := by
        intro x
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter, memNew] at ha hb
        exact hd a ha.1.1 b hb.1.1 ha.1.2 hb.1.2 x ha.2 hb.2
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (∑ i ∈ A, 1) + ∑ i ∈ B, 1 := by
            gcongr
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hone _))
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hone _))
        _ = A.card + B.card := by simp
    have hpairs : (New.filter (fun e => ¬ ∃ x ∈ e, IsHub x)).card ≤ J.card := by
      have hsub : New.filter (fun e => ¬ ∃ x ∈ e, IsHub x) ⊆
          J.image (fun j => s(Sum.inr ((0 : Fin 2), j), Sum.inr ((1 : Fin 2), j))) := by
        intro e he'
        rw [Finset.mem_filter] at he'
        obtain ⟨heN, hnh⟩ := he'
        obtain ⟨hedge, hx⟩ := hc e ((memNew e).1 heN).1 ((memNew e).1 heN).2
        rcases bomb_edge_class σ κ n e hedge with h | ⟨j, rfl⟩
        · exact absurd h hnh
        · rw [Finset.mem_image]
          refine ⟨j, ?_, rfl⟩
          rw [hJ, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hx _ (Sym2.mem_mk_left _ _)).1,
            (hx _ (Sym2.mem_mk_right _ _)).1⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  rw [hJcard, hAcard, hBcard, ← hcard]
  push_cast
  rw [abs_le]
  constructor
  · have : (J.card : ℝ) ≤ New.card := by exact_mod_cast hlow
    have h0 : (0 : ℝ) ≤ A.card := by positivity
    have h1 : (0 : ℝ) ≤ B.card := by positivity
    linarith
  · have : (New.card : ℝ) ≤ A.card + B.card + J.card := by exact_mod_cast hup
    linarith

end FLHelp_endphase

open FluidGreedyMatching.CliqueBomb FLHelp_endphase in
theorem solution (σ : ℝ) (κ : Bool) (n : ℕ) :
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 →
      S'.1 = ∅ ∨ S'.1.card + s ≤ S.1.card) ∧
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      (∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) →
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 → S'.1 = ∅ →
      |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
        (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1) := by
  refine ⟨fun S S' s h => terminates _ S S' s h, fun S S' s H0 h hend => ?_⟩
  exact count_final σ κ n S S'
    (pinv_iter _ (bomb_pair_adj σ κ n) S H0 s S' h) hend
