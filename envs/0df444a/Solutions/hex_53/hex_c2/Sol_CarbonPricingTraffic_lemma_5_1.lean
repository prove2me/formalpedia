-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:26:52.953102+00:00
-- url     : https://prove2.me/submissions/8aa94d0d-6498-4d2c-be59-b0104d10b068

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic.L51

open PANetwork

variable (N : PANetwork)

theorem walkNodes_eq (v : Fin N.nV) (l : List (Fin N.nE)) : N.walkNodes v l = v :: l.map N.head := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp [PANetwork.walkNodes, ih]

theorem isWalk_append (l1 l2 : List (Fin N.nE)) (v w : Fin N.nV) :
    N.IsWalk v (l1 ++ l2) w ↔ ∃ u, N.IsWalk v l1 u ∧ N.IsWalk u l2 w := by
  induction l1 generalizing v with
  | nil => simp [PANetwork.IsWalk]
  | cons e l ih =>
    simp only [List.cons_append, PANetwork.IsWalk, ih]
    constructor
    · rintro ⟨h1, u, h2, h3⟩; exact ⟨u, ⟨h1, h2⟩, h3⟩
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩; exact ⟨h1, u, h2, h3⟩

theorem walkNodes_append (v : Fin N.nV) (l1 l2 : List (Fin N.nE)) :
    N.walkNodes v (l1 ++ l2) = N.walkNodes v l1 ++ l2.map N.head := by
  simp [walkNodes_eq]

theorem tail_mem_walkNodes {u w : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk u l w)
    {e : Fin N.nE} (he : e ∈ l) : N.tail e ∈ N.walkNodes u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    obtain ⟨h1, h2⟩ := hw
    rcases List.mem_cons.1 he with rfl | he
    · simp [PANetwork.walkNodes, h1]
    · simp only [PANetwork.walkNodes, List.mem_cons]; exact Or.inr (ih h2 he)

theorem split_at_node {a b u : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk a l b)
    (hu : u ∈ N.walkNodes a l) :
    ∃ l1 l2, l = l1 ++ l2 ∧ N.IsWalk u l2 b ∧ ∃ L1, N.walkNodes a l = L1 ++ N.walkNodes u l2 := by
  induction l generalizing a with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    subst hu; exact ⟨[], [], rfl, hw, [], rfl⟩
  | cons e l ih =>
    by_cases hua : u = a
    · subst hua; exact ⟨[], e :: l, rfl, hw, [], rfl⟩
    · obtain ⟨h1, h2⟩ := hw
      simp only [PANetwork.walkNodes, List.mem_cons, hua, false_or] at hu
      obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := ih h2 hu
      exact ⟨e :: l1, l2, rfl, hw2, a :: L1, by simp [PANetwork.walkNodes, hL]⟩

theorem nodup_of_walkNodes {v : Fin N.nV} {l : List (Fin N.nE)} (h : (N.walkNodes v l).Nodup) :
    l.Nodup := by
  rw [walkNodes_eq] at h
  exact (List.nodup_cons.1 h).2.of_map _

/-- Every walk contains (as a sublist) a simple path between the same nodes. -/
theorem shortcut : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    ∃ q : N.SPathBetween v w, q.1.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro v w hw
    exact ⟨⟨[], List.nodup_nil, hw, by simp [PANetwork.walkNodes]⟩, List.Sublist.refl _⟩
  | cons e l ih =>
    intro v w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨⟨q, hqn, hqw, hqv⟩, hsub⟩ := ih _ _ h2
    by_cases hv : v ∈ N.walkNodes (N.head e) q
    · obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := split_at_node N hqw hv
      refine ⟨⟨l2, hqn.sublist (List.sublist_append_right _ _), hw2, ?_⟩, ?_⟩
      · rw [hL] at hqv; exact hqv.of_append_right
      · exact ((List.sublist_append_right _ _).trans hsub).trans (List.sublist_cons_self _ _)
    · refine ⟨⟨e :: q, ?_, ⟨h1, hqw⟩, ?_⟩, hsub.cons_cons e⟩
      · refine List.nodup_cons.2 ⟨fun he => hv ?_, hqn⟩
        rw [← h1]; exact tail_mem_walkNodes N hqw he
      · simp only [PANetwork.walkNodes]; exact List.nodup_cons.2 ⟨hv, hqv⟩

/-- Telescoping along a walk. -/
theorem telescope (π : Fin N.nV → ℝ) : ∀ (l : List (Fin N.nE)) (a b : Fin N.nV), N.IsWalk a l b →
    (l.map fun e => π (N.head e) - π (N.tail e)).sum = π b - π a := by
  intro l
  induction l with
  | nil => intro a b h; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro a b h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.sum_cons, ih _ _ h2, h1]; ring

end CarbonPricingTraffic.L51

namespace CarbonPricingTraffic.L51

open PANetwork

variable {N : PANetwork}

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sublist_sum_le {α : Type} {l1 l2 : List α} (hs : l1.Sublist l2) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem ceFlow_nonneg (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (i : Fin N.nI) (e : Fin N.nE) : 0 ≤ N.ceFlow x (i, e) :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem ceFlow_pos_of_used (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    {i : Fin N.nI} {p : N.SPath i} (hp : 0 < x ⟨i, p⟩) {e : Fin N.nE} (he : e ∈ p.1) :
    0 < N.ceFlow x (i, e) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q : N.SPath i =>
    if e ∈ q.1 then x ⟨i, q⟩ else 0) (fun q _ => by
      split_ifs; exacts [hx.1 _, le_refl _]) (Finset.mem_univ p))
  simp [he, hp]

theorem used_of_ceFlow_pos {x : N.PFlow} {i : Fin N.nI} {e : Fin N.nE}
    (h : 0 < N.ceFlow x (i, e)) : ∃ p : N.SPath i, e ∈ p.1 ∧ 0 < x ⟨i, p⟩ := by
  by_contra hne
  push Not at hne
  have : N.ceFlow x (i, e) ≤ 0 := Finset.sum_nonpos fun p _ => by
    split_ifs with he; exacts [hne p he, le_refl _]
  linarith

end CarbonPricingTraffic.L51

open CarbonPricingTraffic CarbonPricingTraffic.L51 PANetwork in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) (x : N.PFlow)
    (hx : x ∈ (N.toInst hN).feasible) :
    x ∈ N.WEq hN t ↔ ∀ i : Fin N.nI, ∃ π : Fin N.nV → ℝ, ∀ e : Fin N.nE,
      (0 < N.ceFlow x (i, e) → N.edgeCost e t (N.load x e) = π (N.head e) - π (N.tail e)) ∧
      (N.ceFlow x (i, e) = 0 → π (N.head e) - π (N.tail e) ≤ N.edgeCost e t (N.load x e)) := by
  classical
  set wt : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load x e) with hwtdef
  have hcost : ∀ ip : (N.toInst hN).Path,
      Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
        (ip.2.1.map wt).sum := pricedCost_eq hN t x
  have hWE : x ∈ N.WEq hN t ↔ ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ →
      (p.1.map wt).sum ≤ (q.1.map wt).sum := by
    simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop]
    constructor
    · rintro ⟨_, h⟩ i p q hp
      have := h i p q hp; rwa [hcost, hcost] at this
    · intro h; refine ⟨hx, fun i p q hp => ?_⟩
      rw [hcost, hcost]; exact h i p q hp
  rw [hWE]
  constructor
  · intro hwe i
    -- edge weights are nonnegative
    have hload : ∀ e, 0 ≤ N.load x e := fun e =>
      Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]
    have hwt : ∀ e, 0 ≤ wt e := fun e =>
      add_nonneg (hN.2.2.2.2.2.2.2.2 e _ (hload e)) (mul_nonneg (hN.2.2.2.2.2.1 e) ht)
    set s := N.src i with hs
    set M : ℝ := ∑ e, wt e with hM
    have hleM : ∀ l : List (Fin N.nE), l.Nodup → (l.map wt).sum ≤ M := by
      intro l hl
      rw [← List.sum_toFinset wt hl]
      exact Finset.sum_le_univ_sum_of_nonneg hwt
    let dv : Fin N.nV → ℝ := fun v => ⨅ q : N.SPathBetween s v, (q.1.map wt).sum
    have dv_le : ∀ v (q : N.SPathBetween s v), dv v ≤ (q.1.map wt).sum := fun v q =>
      ciInf_le (Finite.bddBelow_range _) q
    have le_dv : ∀ v, Nonempty (N.SPathBetween s v) → ∀ c : ℝ,
        (∀ q : N.SPathBetween s v, c ≤ (q.1.map wt).sum) → c ≤ dv v := fun v hv c h => by
      have := hv; exact le_ciInf h
    have dv_att : ∀ v, Nonempty (N.SPathBetween s v) →
        ∃ q : N.SPathBetween s v, dv v = (q.1.map wt).sum := fun v hv => by
      have := hv
      obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := fun q : N.SPathBetween s v => (q.1.map wt).sum)
      exact ⟨q, hq.symm⟩
    let π : Fin N.nV → ℝ := fun v => if Nonempty (N.SPathBetween s v) then dv v else M
    -- relaxation along an edge
    have hF1 : ∀ e, Nonempty (N.SPathBetween s (N.tail e)) →
        Nonempty (N.SPathBetween s (N.head e)) ∧ dv (N.head e) ≤ dv (N.tail e) + wt e := by
      intro e he
      obtain ⟨q, hq⟩ := dv_att _ he
      have hw : N.IsWalk s (q.1 ++ [e]) (N.head e) :=
        (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, rfl⟩
      obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
      refine ⟨⟨r⟩, (dv_le _ r).trans ?_⟩
      have := sublist_sum_le hr wt hwt
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at this
      linarith
    -- a used path is a cheapest path
    have hF2 : ∀ (p : N.SPath i) (e : Fin N.nE), 0 < x ⟨i, p⟩ → e ∈ p.1 →
        Nonempty (N.SPathBetween s (N.tail e)) ∧ dv (N.head e) - dv (N.tail e) = wt e := by
      intro p e hp he
      obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem he
      obtain ⟨hpn, hpw, hpv⟩ := p.2
      rw [hsplit] at hpn hpw hpv
      obtain ⟨u, hw1, hu, hw2⟩ := (isWalk_append N _ _ _ _).1 hpw
      subst hu
      have hpv1 := hpv; rw [walkNodes_append] at hpv1
      let hq1 : N.SPathBetween s (N.tail e) :=
        ⟨p1, hpn.sublist (List.sublist_append_left _ _), hw1, hpv1.of_append_left⟩
      have hpv2 := hpv
      rw [show p1 ++ e :: p2 = (p1 ++ [e]) ++ p2 by simp, walkNodes_append] at hpv2
      let hq2 : N.SPathBetween s (N.head e) :=
        ⟨p1 ++ [e], hpn.sublist (by simp), (isWalk_append N _ _ _ _).2 ⟨_, hw1, rfl, rfl⟩,
          hpv2.of_append_left⟩
      have hcp : (p.1.map wt).sum = (p1.map wt).sum + wt e + (p2.map wt).sum := by
        rw [hsplit]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring
      have hmin : ∀ r : N.SPath i, (p.1.map wt).sum ≤ (r.1.map wt).sum := fun r => hwe i p r hp
      have h1 : dv (N.tail e) = (p1.map wt).sum := by
        refine le_antisymm (dv_le _ hq1) (le_dv _ ⟨hq1⟩ _ fun q => ?_)
        have hw : N.IsWalk s (q.1 ++ e :: p2) (N.snk i) :=
          (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, hw2⟩
        obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
        have := sublist_sum_le hr wt hwt
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this
        have := hmin r; linarith
      have h2 : dv (N.head e) = (p1.map wt).sum + wt e := by
        refine le_antisymm ((dv_le _ hq2).trans (le_of_eq (by
          show ((p1 ++ [e]).map wt).sum = _; simp))) (le_dv _ ⟨hq2⟩ _ fun q => ?_)
        have hw : N.IsWalk s (q.1 ++ p2) (N.snk i) :=
          (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, hw2⟩
        obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
        have := sublist_sum_le hr wt hwt
        simp only [List.map_append, List.sum_append] at this
        have := hmin r; linarith
      exact ⟨⟨hq1⟩, by rw [h1, h2]; ring⟩
    refine ⟨π, fun e => ⟨fun hpos => ?_, fun _ => ?_⟩⟩
    · obtain ⟨p, he, hp⟩ := used_of_ceFlow_pos hpos
      obtain ⟨hr, heq⟩ := hF2 p e hp he
      have hr2 := (hF1 e hr).1
      simp only [π, if_pos hr, if_pos hr2]; exact heq.symm
    · by_cases hr : Nonempty (N.SPathBetween s (N.tail e))
      · obtain ⟨hr2, hle⟩ := hF1 e hr
        simp only [π, if_pos hr, if_pos hr2]; change _ ≤ wt e; linarith
      · have hhead : π (N.head e) ≤ M := by
          simp only [π]; split_ifs with h
          · obtain ⟨q⟩ := h; exact (dv_le _ q).trans (hleM _ q.2.1)
          · exact le_refl _
        simp only [π, if_neg hr]; change _ ≤ wt e; linarith [hwt e]
  · intro h i p q hp
    obtain ⟨π, hπ⟩ := h i
    have hge : ∀ e, π (N.head e) - π (N.tail e) ≤ wt e := fun e => by
      rcases (ceFlow_nonneg hN hx i e).lt_or_eq with hlt | heq
      · exact ((hπ e).1 hlt).ge
      · exact (hπ e).2 heq.symm
    have hq := sum_map_le_sum_map q.1 _ _ fun e _ => hge e
    rw [telescope N π q.1 _ _ q.2.2.1] at hq
    have hpe : (p.1.map wt).sum = (p.1.map fun e => π (N.head e) - π (N.tail e)).sum := by
      congr 1
      exact List.map_congr_left fun e he => (hπ e).1 (ceFlow_pos_of_used hN hx hp he)
    rw [hpe, telescope N π p.1 _ _ p.2.2.1]; exact hq
