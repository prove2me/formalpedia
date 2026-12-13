-- Prove2me | solution 1 for MindUploadOpen.ConvexUnionGap.open_closed_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:27.048264+00:00
-- url     : https://prove2.me/submissions/b4c3cb9c-903d-4633-9ebb-bee269eefb7c

import Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap

namespace OCEHelper

open Metric Set Pointwise


lemma real_dist_add_add (a b c : ℝ) : dist (a + b) (a + c) = dist b c := by
  rw [Real.dist_eq, Real.dist_eq]; congr 1; ring

lemma sd_add_add {d : ℕ} (u v v' : Space d) : dist (u + v) (u + v') = dist v v' := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro b
    show dist (u b + v b) (u b + v' b) ≤ _
    rw [real_dist_add_add]
    exact dist_le_pi_dist v v' b
  · rw [dist_pi_le_iff dist_nonneg]
    intro b
    rw [← real_dist_add_add (u b)]
    exact dist_le_pi_dist (u + v) (u + v') b

lemma sd_comb_le {d : ℕ} {x x' y y' : Space d} {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : dist x x' ≤ r) (h2 : dist y y' ≤ r) :
    dist (a • x + b • y) (a • x' + b • y') ≤ r := by
  have hr : 0 ≤ r := dist_nonneg.trans h1
  rw [dist_pi_le_iff hr]
  intro i
  have e1 := (dist_pi_le_iff hr).1 h1 i
  have e2 := (dist_pi_le_iff hr).1 h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq] at e1 e2 ⊢
  rw [abs_le] at e1 e2 ⊢
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e1a ha, mul_le_mul_of_nonneg_left e2a hb]
  · nlinarith [mul_le_mul_of_nonneg_left e1b ha, mul_le_mul_of_nonneg_left e2b hb]

lemma sd_comb_lt {d : ℕ} {x x' y y' : Space d} {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : dist x x' < r) (h2 : dist y y' < r) :
    dist (a • x + b • y) (a • x' + b • y') < r :=
  lt_of_le_of_lt (sd_comb_le ha hb hab (le_max_left _ _) (le_max_right _ _)) (max_lt h1 h2)

lemma sd_convex_ball {d : ℕ} (c : Space d) (r : ℝ) : Convex ℝ (ball c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ball] at hx hy ⊢
  rw [← Convex.combo_self hab c]
  exact sd_comb_lt ha hb hab hx hy

lemma sd_convex_closedBall {d : ℕ} (c : Space d) (r : ℝ) : Convex ℝ (closedBall c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedBall] at hx hy ⊢
  rw [← Convex.combo_self hab c]
  exact sd_comb_le ha hb hab hx hy

lemma sd_dist_add_self {d : ℕ} (y z : Space d) : dist (y + z) y = dist z 0 := by
  have h := sd_add_add y z 0
  rwa [add_zero] at h

lemma nerve_eq_of {n d : ℕ} (U V : Fin n → Set (Space d))
    (h : ∀ s : Finset (Fin n), s.Nonempty →
      ({x | ∀ i ∈ s, x ∈ U i}.Nonempty ↔ {x | ∀ i ∈ s, x ∈ V i}.Nonempty)) :
    nerveOf U = nerveOf V := by
  ext s
  simp only [nerveOf, commonIntersection, Set.mem_setOf_eq]
  split_ifs with hs
  · rw [convexHull_nonempty_iff, convexHull_nonempty_iff, Set.nonempty_iUnion,
      Set.nonempty_iUnion]
    have key : ∀ i : Fin n, (U i).Nonempty ↔ (V i).Nonempty := by
      intro i
      have := h {i} (Finset.singleton_nonempty i)
      simp only [Finset.mem_singleton, forall_eq] at this
      exact this
    exact exists_congr key
  · exact h s (Finset.nonempty_iff_ne_empty.mpr hs)

lemma convex_ballSub {d : ℕ} {U : Set (Space d)} (hU : Convex ℝ U) (ε : ℝ) :
    Convex ℝ {x : Space d | ball x ε ⊆ U} := by
  intro x hx y hy a b ha hb hab z hz
  set c := a • x + b • y with hc
  set w := z - c with hw
  have hzw : z = c + w := by rw [hw, add_sub_cancel]
  have hwd : dist w 0 < ε := by
    rw [mem_ball, hzw, sd_dist_add_self] at hz; exact hz
  have hxw : x + w ∈ U := hx (by rw [mem_ball, sd_dist_add_self]; exact hwd)
  have hyw : y + w ∈ U := hy (by rw [mem_ball, sd_dist_add_self]; exact hwd)
  have := hU hxw hyw ha hb hab
  have heq : a • (x + w) + b • (y + w) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, hzw]
  rwa [heq] at this

lemma isClosed_ballSub {d : ℕ} (U : Set (Space d)) (ε : ℝ) :
    IsClosed {x : Space d | ball x ε ⊆ U} := by
  have : {x : Space d | ball x ε ⊆ U} = ⋂ y ∈ Uᶜ, {x | ε ≤ dist y x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h y hy
      by_contra hlt
      exact hy (h (by rw [mem_ball]; exact lt_of_not_ge hlt))
    · intro h y hy
      by_contra hyU
      rw [mem_ball] at hy
      exact absurd hy (not_lt.mpr (h y hyU))
  rw [this]
  exact isClosed_biInter fun y _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id)

lemma open_to_closed {n d : ℕ} (U : Fin n → Set (Space d))
    (hU : ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) (hc : Convex ℝ (⋃ i, U i)) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      IsClosed (⋃ i, V i) ∧ Convex ℝ (⋃ i, V i) ∧ nerveOf V = nerveOf U := by
  classical
  let I : Finset (Fin n) → Set (Space d) := fun s => {x | ∀ i ∈ s, x ∈ U i}
  have hIo : ∀ s, IsOpen (I s) := by
    intro s
    have : I s = ⋂ i ∈ s, U i := by ext x; simp [I]
    rw [this]
    exact isOpen_biInter_finset fun i _ => (hU i).1
  have hq : ∀ s : Finset (Fin n), ∃ q : Space d × ℝ, 0 < q.2 ∧
      ((I s).Nonempty → ball q.1 q.2 ⊆ I s) := by
    intro s
    by_cases h : (I s).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hIo s) x hx
      exact ⟨(x, r), hr, fun _ => hb⟩
    · exact ⟨(0, 1), one_pos, fun h' => absurd h' h⟩
  choose q hq0 hq using hq
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s.Nonempty ∧ (I s).Nonempty)
  let P : Set (Space d) := convexHull ℝ (↑(S.image (fun s => (q s).1)) : Set (Space d))
  have hPc : IsCompact P := (Finset.finite_toSet _).isCompact_convexHull ℝ
  have hPsub : P ⊆ ⋃ i, U i := by
    refine convexHull_min ?_ hc
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨⟨i, hi⟩, hI⟩ := hs
    exact Set.mem_iUnion.2 ⟨i, hq s hI (Metric.mem_ball_self (hq0 s)) i hi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hPc (fun i => (hU i).1) hPsub
  set ε := min δ (Finset.univ.inf' Finset.univ_nonempty (fun s => (q s).2)) with hεdef
  have hε : 0 < ε := lt_min hδ ((Finset.lt_inf'_iff _).2 (fun s _ => hq0 s))
  have hεq : ∀ s, ε ≤ (q s).2 := fun s =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ s))
  refine ⟨fun i => P ∩ {x | ball x ε ⊆ U i}, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hPc.isClosed.inter (isClosed_ballSub _ _),
      (convex_convexHull ℝ _).inter (convex_ballSub (hU i).2 ε)⟩
  · have : (⋃ i, P ∩ {x | ball x ε ⊆ U i}) = P := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun i => Set.inter_subset_left
      · intro x hx
        obtain ⟨i, hi⟩ := hleb x hx
        exact Set.mem_iUnion.2 ⟨i, hx, (ball_subset_ball (min_le_left _ _)).trans hi⟩
    rw [this]; exact hPc.isClosed
  · have : (⋃ i, P ∩ {x | ball x ε ⊆ U i}) = P := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun i => Set.inter_subset_left
      · intro x hx
        obtain ⟨i, hi⟩ := hleb x hx
        exact Set.mem_iUnion.2 ⟨i, hx, (ball_subset_ball (min_le_left _ _)).trans hi⟩
    rw [this]; exact convex_convexHull ℝ _
  · apply nerve_eq_of
    intro s hs
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => (hx i hi).2 (Metric.mem_ball_self hε)⟩
    · intro hI
      refine ⟨(q s).1, fun i hi => ⟨?_, ?_⟩⟩
      · apply subset_convexHull
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hI⟩, rfl⟩
      · intro y hy
        exact hq s hI (ball_subset_ball (hεq s) hy) i hi

lemma exists_eps {n d : ℕ} (W : Fin n → Set (Space d)) (hW : ∀ i, IsCompact (W i))
    (s : Finset (Fin n)) (hs : s.Nonempty) (h : ¬ {x | ∀ i ∈ s, x ∈ W i}.Nonempty) :
    ∃ ε > 0, ¬ {x | ∀ i ∈ s, x ∈ W i + ball (0 : Space d) ε}.Nonempty := by
  obtain ⟨j, hj⟩ := hs
  by_contra hcon
  push_neg at hcon
  let t : ℕ → Set (Space d) := fun m =>
    {x | ∀ i ∈ s, x ∈ W i + closedBall (0 : Space d) (1 / ((m : ℝ) + 1))}
  have htc : ∀ m, IsClosed (t m) := by
    intro m
    have : t m = ⋂ i ∈ s, (W i + closedBall (0 : Space d) (1 / ((m : ℝ) + 1))) := by
      ext x; simp [t]
    rw [this]
    exact isClosed_biInter fun i _ => ((hW i).add (isCompact_closedBall _ _)).isClosed
  have htd : ∀ m, t (m + 1) ⊆ t m := by
    intro m x hx i hi
    refine Set.add_subset_add_left (closedBall_subset_closedBall ?_) (hx i hi)
    push_cast
    gcongr
    linarith
  have htn : ∀ m, (t m).Nonempty := by
    intro m
    obtain ⟨x, hx⟩ := hcon (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨x, fun i hi => Set.add_subset_add_left ball_subset_closedBall (hx i hi)⟩
  have ht0 : IsCompact (t 0) := by
    refine ((hW j).add (isCompact_closedBall (0 : Space d) (1 / ((0 : ℕ) + 1 : ℝ)))).of_isClosed_subset
      (htc 0) ?_
    intro x hx
    exact hx j hj
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn ht0 htc
  apply h
  refine ⟨x, fun i hi => ?_⟩
  rw [← (hW i).isClosed.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hxm : x ∈ t m := Set.mem_iInter.1 hx m
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.1 (hxm i hi)
  refine ⟨y, hy, ?_⟩
  rw [mem_closedBall] at hz
  rw [sd_dist_add_self]
  exact lt_of_le_of_lt hz hm

lemma closed_to_open {n d : ℕ} (V : Fin n → Set (Space d))
    (hV : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) (hc : Convex ℝ (⋃ i, V i)) :
    ∃ U : Fin n → Set (Space d), (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      Convex ℝ (⋃ i, U i) ∧ nerveOf U = nerveOf V := by
  classical
  let I : Finset (Fin n) → Set (Space d) := fun s => {x | ∀ i ∈ s, x ∈ V i}
  have hp : ∀ s : Finset (Fin n), ∃ p : Space d, (I s).Nonempty → p ∈ I s := by
    intro s
    by_cases h : (I s).Nonempty
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose p hp using hp
  set R : ℝ := Finset.univ.sum (fun s => dist (p s) 0) with hR
  have hpR : ∀ s, dist (p s) 0 ≤ R := fun s =>
    Finset.single_le_sum (f := fun s => dist (p s) 0) (fun _ _ => dist_nonneg) (Finset.mem_univ s)
  let W : Fin n → Set (Space d) := fun i => V i ∩ closedBall 0 R
  have hWc : ∀ i, IsCompact (W i) := fun i => (isCompact_closedBall 0 R).inter_left (hV i).1
  have hWconv : Convex ℝ (⋃ i, W i) := by
    have : (⋃ i, W i) = (⋃ i, V i) ∩ closedBall 0 R := (Set.iUnion_inter _ _).symm
    rw [this]; exact hc.inter (sd_convex_closedBall 0 R)
  have hWV : ∀ s : Finset (Fin n),
      ({x | ∀ i ∈ s, x ∈ W i}.Nonempty ↔ (I s).Nonempty) := by
    intro s
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, fun i hi => (hx i hi).1⟩
    · intro hI
      refine ⟨p s, fun i hi => ⟨hp s hI i hi, ?_⟩⟩
      rw [mem_closedBall]; exact hpR s
  have he : ∀ s : Finset (Fin n), ∃ e : ℝ, 0 < e ∧
      (s.Nonempty → ¬ {x | ∀ i ∈ s, x ∈ W i}.Nonempty →
        ¬ {x | ∀ i ∈ s, x ∈ W i + ball (0 : Space d) e}.Nonempty) := by
    intro s
    by_cases h : s.Nonempty ∧ ¬ {x | ∀ i ∈ s, x ∈ W i}.Nonempty
    · obtain ⟨e, he, he'⟩ := exists_eps W hWc s h.1 h.2
      exact ⟨e, he, fun _ _ => he'⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he0 he using he
  set ε := Finset.univ.inf' Finset.univ_nonempty e with hεdef
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 (fun s _ => he0 s)
  have hεe : ∀ s, ε ≤ e s := fun s => Finset.inf'_le _ (Finset.mem_univ s)
  refine ⟨fun i => W i + ball (0 : Space d) ε, ?_, ?_, ?_⟩
  · intro i
    exact ⟨isOpen_ball.add_left,
      ((hV i).2.inter (sd_convex_closedBall 0 R)).add (sd_convex_ball 0 ε)⟩
  · rw [← Set.iUnion_add]; exact hWconv.add (sd_convex_ball 0 ε)
  · apply nerve_eq_of
    intro s hs
    rw [← hWV s]
    constructor
    · intro hT
      by_contra hW
      obtain ⟨x, hx⟩ := hT
      exact he s hs hW ⟨x, fun i hi =>
        Set.add_subset_add_left (ball_subset_ball (hεe s)) (hx i hi)⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, fun i hi => Set.mem_add.2 ⟨x, hx i hi, 0, Metric.mem_ball_self hε, add_zero x⟩⟩

end OCEHelper

theorem solution
    (n d : ℕ) (K : Code n) (hK : IsSimplicial K) :
    UnionRepresentable n d K ↔ ClosedUnionRepresentable n d K := by
  constructor
  · rintro ⟨U, hU, hc, hK'⟩
    obtain ⟨V, hV, hcl, hcv, hn⟩ := OCEHelper.open_to_closed U hU hc
    exact ⟨V, hV, hcl, hcv, hn.trans hK'⟩
  · rintro ⟨V, hV, _, hcv, hK'⟩
    obtain ⟨U, hU, hc, hn⟩ := OCEHelper.closed_to_open V hV hcv
    exact ⟨U, hU, hc, hn.trans hK'⟩
