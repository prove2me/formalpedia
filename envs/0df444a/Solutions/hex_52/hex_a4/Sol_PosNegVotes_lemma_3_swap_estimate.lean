-- Prove2me | solution 1 for PosNegVotes.lemma_3_swap_estimate
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:54.182087+00:00
-- url     : https://prove2.me/submissions/072401f2-6e5e-4545-93f8-9f16d2e70be4

import Mathlib
import Definitions.hex_52.hex_12.Def_PosNegVotes_Theorem2Construction

set_option maxHeartbeats 1200000
open PosNegVotes Finset

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

private abbrev Edge (C : Type*) := Finset (C ⊕ C) × Finset (C ⊕ C)

private noncomputable def fee (u n : ℕ) : ℝ := (n : ℝ)/u +
  if n = 2 then 1 / ((u : ℝ)*(u-1 : ℝ)) else 0

private lemma denom (u : ℕ) : 0 ≤ (u : ℝ)*(u-1 : ℝ) := by
  rcases Nat.eq_zero_or_pos u with h | h
  · simp [h]
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

private lemma feeNonneg (u n : ℕ) : 0 ≤ fee u n := by
  have := denom u
  unfold fee; split <;> positivity

private lemma feeBound (u n : ℕ) :
    (if n = 2 then 1/(u : ℝ) + 1/((u : ℝ)-1) else if n = 1 then 1/(u : ℝ) else 0) ≤ fee u n := by
  split
  next h =>
    subst n
    by_cases h : u ≤ 1
    · interval_cases u <;> norm_num [fee]
    have hu : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
    have hu' : 0 < (u : ℝ) := by linarith
    have hu'' : 0 < (u : ℝ)-1 := by linarith
    norm_num [fee]; field_simp; linarith
  next h => split
            next h' => subst n; simp [fee]
            next => exact feeNonneg u n

private noncomputable def bill (E : Election V C) (W : Finset C) (i : V) (e : Edge C) : ℝ :=
  fee (E.utility i W) (E.ballotItems i ∩ e.2).card

private lemma billUnion (f : Edge C → ℝ) (hf : ∀ e, 0 ≤ f e) (P Q : Finset (Edge C)) :
    ∑ e ∈ P ∪ Q, f e ≤ (∑ e ∈ P, f e) + ∑ e ∈ Q, f e := by
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg (fun e _ => hf e))

private noncomputable def mark (A : Finset C) (c : C) : ℝ := if c ∈ A then 1 else 0

private lemma markSum (A P : Finset C) : ∑ c ∈ P, mark A c = (P ∩ A).card := by
  have he : P.filter (· ∈ A) = P ∩ A := by ext; simp
  simp [mark, ← sum_filter, he]

private lemma billPos (E : Election V C) (W : Finset C) (i : V) (x : C) (L : Finset (C ⊕ C)) :
    bill E W i (L, {Sum.inl x}) = mark (E.A i) x / E.utility i W := by
  by_cases h : x ∈ E.A i
  · have he : E.ballotItems i ∩ {Sum.inl x} = {Sum.inl x} := inter_eq_right.mpr (singleton_subset_iff.mpr (inl_mem_disjSum.mpr h))
    simp [bill,he,fee,mark,h]
  · have he : E.ballotItems i ∩ {Sum.inl x} = ∅ := by ext z; simp [Election.ballotItems]; grind [inl_mem_disjSum]
    simp [bill,he,fee,mark,h]

private lemma billNeg (E : Election V C) (W : Finset C) (i : V) (x : C) (L : Finset (C ⊕ C)) :
    bill E W i (L, {Sum.inr x}) = mark (E.D i) x / E.utility i W := by
  by_cases h : x ∈ E.D i
  · have he : E.ballotItems i ∩ {Sum.inr x} = {Sum.inr x} := inter_eq_right.mpr (singleton_subset_iff.mpr (inr_mem_disjSum.mpr h))
    simp [bill,he,fee,mark,h]
  · have he : E.ballotItems i ∩ {Sum.inr x} = ∅ := by ext z; simp [Election.ballotItems]; grind [inr_mem_disjSum]
    simp [bill,he,fee,mark,h]

private lemma billBoth (E : Election V C) (W : Finset C) (i : V) (x y : C) (L : Finset (C ⊕ C)) :
    bill E W i (L, {Sum.inr x, Sum.inl y}) =
      mark (E.D i) x / E.utility i W + mark (E.A i) y / E.utility i W +
      mark (E.D i) x * mark (E.A i) y / ((E.utility i W : ℝ) * (E.utility i W - 1 : ℝ)) := by
  have he : E.ballotItems i ∩ {Sum.inr x, Sum.inl y} =
      (if x ∈ E.D i then {Sum.inr x} else ∅) ∪ (if y ∈ E.A i then {Sum.inl y} else ∅) := by
    ext c; cases c <;> by_cases hx : x ∈ E.D i <;> by_cases hy : y ∈ E.A i <;>
      simp [Election.ballotItems,hx,hy] <;> grind
  unfold bill; rw [he]
  by_cases hx : x ∈ E.D i <;> by_cases hy : y ∈ E.A i <;> simp [fee,mark,hx,hy] <;> ring

private lemma rotateImage (r : ℕ) (B : Finset C) (bl : ℕ → C) (h : (range r).image bl = B)
    (hb : B.card = r) (j : ℕ) : (range r).image (fun t => bl ((t+j)%r)) = B := by
  let f := fun t => (t+j)%r
  have hi : Set.InjOn f ↑(range r) := by
    intro x hx y hy he
    have hxy : x % r = y % r := Nat.ModEq.add_right_cancel' j he
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at hxy
  have hf : (range r).image f = range r := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by have := mem_range.mp ht; omega))
    · rw [card_image_of_injOn hi]
  rw [← h]
  change (range r).image (bl ∘ f) = _
  rw [← image_image, hf]

private lemma oneRound (E : Election V C) (S : Finset V) (W A : Finset C) (al bl : ℕ → C)
    (i : V) (p r : ℕ) (hp : p = A.card - (A ∩ W).card) (hr : r = E.k - (A ∩ W).card)
    (hpr : p ≤ r) (hB : (W \ A).card = r) (hbl : (range r).image bl = W \ A)
    (hdis : Disjoint A (E.commonDisapproved S)) (j : ℕ) :
    (∑ e ∈ E.swaps S W A al bl j, bill E W i e) ≤
      (∑ x ∈ A ∩ W, mark (E.A i) x / E.utility i W) +
      (∑ x ∈ E.commonDisapproved S \ W, mark (E.D i) x / E.utility i W) +
      (∑ y ∈ W \ A, mark (E.A i) y / E.utility i W) +
      (∑ t ∈ range p, mark (E.D i) (al t) / E.utility i W) +
      ∑ t ∈ range p, mark (E.D i) (al t) * mark (E.A i) (bl ((t+j)%r)) /
        ((E.utility i W : ℝ) * (E.utility i W - 1 : ℝ)) := by
  let D := E.commonDisapproved S
  let φ := fun t => bl ((t+j)%r)
  let F := (range p).image φ
  let Y := (D ∩ W) \ (F.filter (· ∈ D))
  let g := fun c => mark (E.A i) c / E.utility i W
  let v := fun t => mark (E.D i) (al t) / E.utility i W + g (φ t) +
      mark (E.D i) (al t) * mark (E.A i) (φ t) / ((E.utility i W : ℝ) * (E.utility i W - 1 : ℝ))
  have hf : (range r).image φ = W \ A := rotateImage r _ bl hbl hB j
  have hi : Set.InjOn φ ↑(range r) := card_image_iff.mp (by rw [hf,hB,card_range])
  have hsub : range p ⊆ range r := range_mono hpr
  have hY : Y ⊆ (W \ A) \ F := by
    intro c hc
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    obtain ⟨hd,hw⟩ := mem_inter.mp h1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,fun ha => disjoint_left.mp hdis ha hd⟩,
      fun h => h2 (mem_filter.mpr ⟨h,hd⟩)⟩
  have hF : F ⊆ W \ A := hf ▸ image_subset_image hsub
  have hy : (∑ c ∈ Y, g c) + ∑ t ∈ range p, g (φ t) ≤ ∑ y ∈ W \ A, g y := by
    have hsum : ∑ t ∈ range p, g (φ t) = ∑ y ∈ F, g y := (sum_image (hi.mono hsub)).symm
    rw [hsum, ← sum_sdiff hF]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg hY (by intro c _ _; unfold g mark; split <;> positivity)) le_rfl
  have hsplit := sum_filter_add_sum_filter_not (range p) (fun t => φ t ∈ D) v
  unfold v at hsplit
  rw [sum_add_distrib (s := range p),sum_add_distrib (s := range p)] at hsplit
  have hn : ∀ e, 0 ≤ bill E W i e := fun _ => feeNonneg _ _
  have un := billUnion (bill E W i) hn
  have im (s : Finset ℕ) (f : ℕ → Edge C) :
      (∑ e ∈ s.image f, bill E W i e) ≤ ∑ x ∈ s, bill E W i (f x) :=
    sum_image_le_of_nonneg (fun e _ => hn e)
  have imC (s : Finset C) (f : C → Edge C) :
      (∑ e ∈ s.image f, bill E W i e) ≤ ∑ x ∈ s, bill E W i (f x) :=
    sum_image_le_of_nonneg (fun e _ => hn e)
  unfold Election.swaps
  dsimp only
  rw [← hr, ← hp]
  apply le_trans (un _ _)
  apply le_trans (add_le_add (un _ _) (im _ _))
  apply le_trans (add_le_add (add_le_add (un _ _) (im _ _)) le_rfl)
  apply le_trans (add_le_add (add_le_add (add_le_add (un _ _) (imC _ _)) le_rfl) le_rfl)
  apply le_trans (add_le_add (add_le_add (add_le_add (add_le_add (imC _ _) (imC _ _)) le_rfl) le_rfl) le_rfl)
  simp only [billPos,billNeg,billBoth]
  unfold Y F g φ D at *
  linarith only [hy,hsplit]

private lemma crossCost (u a b : ℕ) (h : a+b ≤ u) :
    (a : ℝ) * b / ((u : ℝ) * (u-1 : ℝ)) < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hua : (a : ℝ) < u := by exact_mod_cast (show a < u by omega)
  have hub : (b : ℝ) + 1 ≤ u := by exact_mod_cast (show b + 1 ≤ u by omega)
  have hbp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hup : (0 : ℝ) < u := by linarith
  rw [div_lt_one (mul_pos hup (by linarith : (0 : ℝ) < u-1))]
  exact (mul_lt_mul_of_pos_right hua hbp).trans_le (mul_le_mul_of_nonneg_left (by linarith) hup.le)

private lemma utilityEq (E : Election V C) (W : Finset C) (i : V) :
    E.utility i W = (W ∩ E.A i).card + (E.D i \ W).card := by
  have he : E.ballotItems i ∩ completeOutcome W = (W ∩ E.A i).disjSum (E.D i \ W) := by
    ext c; cases c <;> simp [Election.ballotItems, completeOutcome, and_comm]
  rw [Election.utility, he, card_disjSum]

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (W Aplus : Finset C) (al bl : ℕ → C)
    (hS : S.Nonempty) (hSV : S ≠ Finset.univ)
    (hW : W.card = E.k)
    (hAplus : Aplus ⊆ E.commonApproved S)
    (hAplus_card : Aplus.card = min E.k (E.commonApproved S).card)
    (ha : (Aplus ∩ W).card < E.k)
    (hal : (Finset.range (Aplus.card - (Aplus ∩ W).card)).image al = Aplus \ W)
    (hbl : (Finset.range (E.k - (Aplus ∩ W).card)).image bl = W \ Aplus)
    (hwlog : ∀ i ∉ S, ∀ c, c ∉ W → c ∈ E.D i → c ∈ Aplus ∨ c ∈ E.commonDisapproved S) :
    -(((E.k - (Aplus ∩ W).card : ℕ) : ℝ) + 1) * ((Fintype.card V : ℝ) - S.card) <
      E.swapLoss S W Aplus al bl := by
  let A := Aplus
  let D := E.commonDisapproved S
  let P := A \ W
  let B := W \ A
  let p := A.card - (A ∩ W).card
  let r := E.k - (A ∩ W).card
  have hp : P.card = p := by
    have := card_sdiff_add_card_inter A W; unfold P p; omega
  have hb : B.card = r := by
    have h := card_sdiff_add_card_inter W A; rw [inter_comm] at h; unfold B r; omega
  have hpr : p ≤ r := by unfold p r A; omega
  have hdis : Disjoint A D := by
    obtain ⟨i, hi⟩ := hS
    exact disjoint_left.mpr fun c hc hd => disjoint_left.mp (E.disjoint_AD i)
      ((mem_filter.mp (hAplus hc)).2 i hi) ((mem_filter.mp hd).2 i hi)
  have hal' : (range p).image al = P := hal
  have hbl' : (range r).image bl = B := hbl
  have hia : Set.InjOn al ↑(range p) := card_image_iff.mp (by rw [hal',hp,card_range])
  have hrot (t : ℕ) : (range r).image (fun j => bl ((t+j)%r)) = B := by
    simpa only [add_comm t] using rotateImage r B bl hbl' hb t
  have each (i : V) : (∑ j ∈ range r, ∑ e ∈ E.swaps S W A al bl j, bill E W i e) < (r : ℝ) + 1 := by
    let u := E.utility i W
    let f := fun x => mark (E.A i) x / u
    let g := fun x => mark (E.D i) x / u
    have hpos : (∑ x ∈ A ∩ W, f x) + ∑ y ∈ B, f y = ∑ y ∈ W, f y := by
      rw [inter_comm A W]; exact sum_inter_add_sum_sdiff _ _ _
    have hneg : (∑ x ∈ D \ W, g x) + ∑ t ∈ range p, g (al t) ≤ ∑ x ∈ E.D i \ W, g x := by
      have hlabel : (∑ t ∈ range p, g (al t)) = ∑ x ∈ P, g x := by rw [← sum_image hia,hal']
      rw [hlabel, ← sum_union (show Disjoint (D \ W) P from hdis.symm.mono sdiff_subset sdiff_subset)]
      have he : ∑ x ∈ E.D i \ W, g x = ∑ x ∈ univ \ W, g x := by
        apply (sum_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) ?_).symm.symm
        intro x hx hn
        have hdx : x ∉ E.D i := fun h => hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hx).2⟩)
        simp [g,mark,hdx]
      rw [he]
      apply sum_le_sum_of_subset_of_nonneg
      · exact union_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
          (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      · intro x _ _; unfold g mark; split <;> positivity
    have hbase : (∑ x ∈ A ∩ W, f x) + (∑ x ∈ D \ W, g x) + (∑ y ∈ B, f y) +
        (∑ t ∈ range p, g (al t)) ≤ 1 := by
      have htot : (∑ x ∈ W, f x) + ∑ x ∈ E.D i \ W, g x ≤ 1 := by
        unfold f g
        rw [← sum_div,← sum_div,markSum,markSum,inter_eq_left.mpr sdiff_subset,← add_div]
        apply div_le_one_of_le₀ _ (by positivity)
        exact_mod_cast (utilityEq E W i).symm.le
      linarith only [hpos,hneg,htot]
    have hc : (P ∩ E.D i).card + (B ∩ E.A i).card ≤ u := by
      unfold u; rw [utilityEq,add_comm]; apply Nat.add_le_add
      · exact card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))
      · apply card_le_card; intro x hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩
    have hcost : (∑ j ∈ range r, ∑ t ∈ range p, mark (E.D i) (al t) * mark (E.A i) (bl ((t+j)%r)) /
        ((u : ℝ)*(u-1 : ℝ))) < 1 := by
      rw [sum_comm]
      have hsum (t : ℕ) : ∑ j ∈ range r, mark (E.A i) (bl ((t+j)%r)) = (B ∩ E.A i).card := by
        have hi : Set.InjOn (fun j => bl ((t+j)%r)) ↑(range r) := card_image_iff.mp
          (by rw [hrot,hb,card_range])
        rw [← markSum, ← hrot t, sum_image hi]
      simp only [← sum_div,← mul_sum,hsum,← sum_mul]
      have hh : ∑ t ∈ range p, mark (E.D i) (al t) = (P ∩ E.D i).card := by
        rw [← markSum,← hal',sum_image hia]
      rw [hh]; exact crossCost _ _ _ hc
    apply lt_of_le_of_lt (sum_le_sum (s := range r) (fun j _ =>
      oneRound E S W A al bl i p r rfl rfl hpr hb hbl hdis j))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    exact add_lt_add_of_le_of_lt (mul_le_of_le_one_right (by positivity) hbase) hcost
  let U := univ \ S
  have hne : U.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, i ∈ S from fun h => hSV (eq_univ_of_forall h))
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  have htot := sum_lt_sum_of_nonempty hne (fun i _ => each i)
  rw [sum_const,nsmul_eq_mul,show U.card = Fintype.card V - S.card by
    unfold U; rw [card_sdiff_of_subset (subset_univ _),card_univ],Nat.cast_sub S.card_le_univ] at htot
  unfold Election.swapLoss
  rw [neg_mul,neg_lt_neg_iff,mul_comm]
  apply lt_of_le_of_lt _ htot
  rw [sum_comm (s := U)]
  apply sum_le_sum; intro j hj
  rw [sum_comm (s := U)]
  apply sum_le_sum; intro e he
  exact sum_le_sum (fun i hi => feeBound _ _)
