-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_24
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:57.947296+00:00
-- url     : https://prove2.me/submissions/2226e9b8-bdb2-4c57-b5e6-5c3c3f98ffca

import Definitions.hex_4e.hex_30.Def_ARTreeCover_RadiusLE
import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_c6.hex_2d.Def_ARTreeCover_Supplement_IsAlmostRamseyTree

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

private inductive Hops (B : Finset V) (c : V) : V → ℕ → Prop where
  | root (hc : c ∈ B) : Hops B c c 0
  | step {x y : V} {i : ℕ} (h : Hops B c x i) (hy : y ∈ B) (e : R x y) : Hops B c y (i + 1)

omit [DecidableEq V] in
private theorem enlarge {B C : Finset V} (hs : B ⊆ C) {c y : V} {i : ℕ}
    (h : Hops R B c y i) : Hops R C c y i := by
  induction h with
  | root hc => exact .root (hs hc)
  | step _ hy e ih => exact .step ih (hs hy) e

private def Layer (k : ℕ) (S : Finset V) : Prop :=
  ∃ P : Set (Finset V),
    (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B ⊆ S ∧ ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) ∧
    (∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, R x y → A = B)

omit [DecidableEq V] in
private theorem grow (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (D.card : ℝ) ≤ q * B.card ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc⟩ := hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j ≤ B.card ∧ (0 < j → q ^ j < B.card) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * B.card < D.card := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) < D.card := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, _, hBU, _, _, hb⟩ := aux k le_rfl
  exact (hb hk).not_ge ((Nat.cast_le.mpr (Finset.card_le_card hBU)).trans hsize)

private theorem phase (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (U.card : ℝ) ≤ q * S.card ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := grow R hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      ((Nat.cast_le.mpr (Finset.card_le_card hlt.1)).trans hsize)
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hDU)
      push_cast at heq
      linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

end Layers

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

private theorem route_ball [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) (hu : ∀ x, G.dist a x ≤ r → x ∈ U) :
    Route G U a b r := by
  classical
  have hall : G.distIn Set.univ a b ≤ r := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall hr
  refine ⟨p, ?_, hw⟩
  intro x hx
  apply hu
  refine iInf_le_of_le (p.takeUntil x hx) (le_trans ?_ hw)
  have he := congrArg G.walkWeight (p.take_spec hx)
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  exact (le_add_right le_rfl).trans_eq he

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Expansion
variable {V : Type} [Fintype V] (G : WGraph V) (Δ : ℝ)

private def Touch (x y : V) : Prop :=
  ∃ z, G.dist x z ≤ ENNReal.ofReal Δ ∧ G.dist y z ≤ ENNReal.ofReal Δ

private noncomputable def expandBlock (B : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ x ∈ B, G.dist x z ≤ ENNReal.ofReal Δ)

private theorem mem_expand (B : Finset V) (z : V) : z ∈ expandBlock G Δ B ↔
    ∃ x ∈ B, G.dist x z ≤ ENNReal.ofReal Δ := by
  classical
  simp [expandBlock]

private theorem block_subset (B : Finset V) : B ⊆ expandBlock G Δ B := by
  intro x hx
  exact (mem_expand G Δ B x).mpr ⟨x, hx, by simp [graph_self]⟩

private theorem block_route {B : Finset V} {x z : V} (hx : x ∈ B) (hz : G.dist x z ≤ ENNReal.ofReal Δ) :
    Route G (↑(expandBlock G Δ B)) x z (ENNReal.ofReal Δ) :=
  route_ball G hz ENNReal.ofReal_ne_top fun y hy => (mem_expand G Δ B y).mpr ⟨x, hx, hy⟩

private theorem block_hops (hΔ : 0 < Δ) {B : Finset V} {c x : V} {i : ℕ}
    (h : Hops (Touch G Δ) B c x i) :
    x ∈ B ∧ Route G (↑(expandBlock G Δ B)) c x (ENNReal.ofReal (2 * i * Δ)) := by
  induction h with
  | root hc =>
    refine ⟨hc, SimpleGraph.Walk.nil, ?_, by simp [WGraph.walkWeight]⟩
    simpa using block_subset G Δ B hc
  | @step a b i _ hb e ih =>
    obtain ⟨z, ha, hbz⟩ := e
    have hab := route_add G (block_route G Δ ih.1 ha) (route_rev G (block_route G Δ hb hbz))
    refine ⟨hb, ?_⟩
    rw [Nat.cast_succ, show 2 * ((i : ℝ) + 1) * Δ = 2 * i * Δ + (Δ + Δ) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hΔ.le hΔ.le]
    exact route_add G ih.2 hab

private theorem block_radius (hΔ : 0 < Δ) {B : Finset V} {k : ℕ}
    (h : ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops (Touch G Δ) B c x i) :
    RadiusLE G true (expandBlock G Δ B) ((2 * k - 1) * Δ) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, block_subset G Δ B hc, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxz⟩ := (mem_expand G Δ B z).mp hz
  obtain ⟨i, hi, hh⟩ := h x hx
  refine (route_le G (route_add G (block_hops G Δ hΔ hh).2 (block_route G Δ hx hxz))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hΔ.le]
  apply ENNReal.ofReal_le_ofReal
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  nlinarith

private theorem lift_layer [DecidableEq V] (hΔ : 0 < Δ) {S : Finset V} {k : ℕ}
    (h : Layer (Touch G Δ) k S) :
    ∃ Q : Finpartition (Finset.univ : Finset V),
      (∀ C ∈ Q.parts, RadiusLE G true C ((2 * k - 1) * Δ)) ∧
      ∀ x ∈ S, ∃ C ∈ Q.parts, ∀ z, G.dist x z ≤ ENNReal.ofReal Δ → z ∈ C := by
  obtain ⟨P, hcov, hgood, hsep⟩ := h
  obtain ⟨Q, hQ, hparts⟩ := complete_parts (expandBlock G Δ '' P) (by
    rintro _ ⟨B, hb, rfl⟩
    obtain ⟨c, hc, _⟩ := (hgood B hb).2
    exact ⟨c, block_subset G Δ _ hc⟩) (by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ z hza hzb
    obtain ⟨x, hx, hxz⟩ := (mem_expand G Δ _ _).mp hza
    obtain ⟨y, hy, hyz⟩ := (mem_expand G Δ _ _).mp hzb
    rw [hsep A ha B hb x hx y hy ⟨z, hxz, hyz⟩])
  refine ⟨Q, ?_, ?_⟩
  · intro C hc
    rcases hparts C hc with ⟨B, hb, rfl⟩ | ⟨x, rfl⟩
    · exact block_radius G Δ hΔ (hgood B hb).2
    · exact singleton_radius G _ _
  · intro x hx
    obtain ⟨B, hb, hm⟩ := hcov x hx
    exact ⟨expandBlock G Δ B, hQ _ ⟨B, hb, rfl⟩,
      fun z hz => (mem_expand G Δ B z).mpr ⟨x, hm, hz⟩⟩

end Expansion

section Forests
open SimpleGraph
variable {V : Type}

private def arrows {β : Type} [LinearOrder β] (p : V → V) (r : V → β) : SimpleGraph V where
  Adj x y := (p x = y ∧ r y < r x) ∨ (p y = x ∧ r x < r y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by simp at h⟩

private theorem arrows_acyclic {β : Type} [LinearOrder β] (p : V → V) (r : V → β) :
    (arrows p r).IsAcyclic := by
  classical
  intro a w hw
  obtain ⟨x, hx, hm⟩ := w.support.toFinset.exists_max_image r
    ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hs := List.mem_toFinset.mp hx
  let t := w.rotate x hs
  have ht : t.IsCycle := hw.rotate hs
  have unique : ∀ y ∈ t.support, (arrows p r).Adj x y → p x = y := by
    intro y hy he
    have hle := hm y (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x hs).mp hy))
    exact (he.resolve_right (fun h => hle.not_gt h.2)).1
  apply ht.snd_ne_penultimate
  exact (unique _ (t.getVert_mem_support _) (Walk.adj_snd ht.not_nil)).symm.trans
    (unique _ (t.getVert_mem_support _) (Walk.adj_penultimate ht.not_nil).symm)

private def Close (A : WForest V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ w : A.graph.Walk a b, (w.edges.map A.w).sum ≤ r

private theorem through_root (A : WForest V) {a b c : V} {r : ℝ≥0∞}
    (ha : Close A a c r) (hb : Close A b c r) : A.dist a b ≤ r + r := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine iInf_le_of_le (p.append q.reverse) ?_
  simpa using add_le_add hp hq

private theorem first_edge [Fintype V] (G : WGraph V) {U : Set V} {x z : V}
    (hne : x ≠ z) (hfin : G.distIn U x z ≠ ∞) :
    ∃ y ∈ U, G.graph.Adj x y ∧
      ENNReal.ofReal (G.w s(x, y)) + G.distIn U y z ≤ G.distIn U x z := by
  obtain ⟨p, hp, hw⟩ := route_min G le_rfl hfin
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x y z he p =>
    have hmem : ∀ a ∈ p.support, a ∈ U := fun a ha => hp a (by simp [ha])
    refine ⟨y, hmem y p.start_mem_support, he, ?_⟩
    have hle : G.distIn U y z ≤ G.walkWeight p := iInf_le_of_le p (iInf_le _ hmem)
    exact (add_le_add le_rfl hle).trans (by simpa [WGraph.walkWeight] using hw)

private theorem spanning_bound (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

variable [Fintype V] [DecidableEq V]

private theorem strong_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hrad : ∀ B ∈ P.parts, RadiusLE G true B R) :
    ∃ A : WForest V, A.IsSpanning G ∧
      ∀ x y, P.part x = P.part y → A.dist x y ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ c ∈ B.val, ∀ x ∈ B.val,
      G.distIn B.val c x ≤ ENNReal.ofReal R := fun B => hrad B.val B.property
  choose center _ hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  let d := fun x : V => G.distIn (P.part x) x (c x)
  have hd : ∀ x, d x ≤ ENNReal.ofReal R := by
    intro x
    have h := hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _))
    exact route_le G (route_rev G (route_min G h ENNReal.ofReal_ne_top))
  have hfin : ∀ x, d x ≠ ∞ := fun x => (hd x).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hparent : ∀ x, ∃ y, (x = c x ∧ y = x) ∨
      (G.graph.Adj x y ∧ c x = c y ∧ d y < d x ∧ ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x) := by
    intro x
    by_cases hx : x = c x
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    obtain ⟨y, hy, he, hw⟩ := first_edge G hx (hfin x)
    have hy' := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hy
    have hc := heq y x hy'
    have hw' : ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x := by
      simpa only [d, hy', hc] using hw
    have hp := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr he))
    exact ⟨y, Or.inr ⟨he, hc.symm,
      (ENNReal.lt_add_right (hfin y) hp.ne').trans_le (by rw [add_comm]; exact hw'), hw'⟩⟩
  choose p hp using hparent
  have hgraph : arrows p d ≤ G.graph := by
    have hdir : ∀ x, d (p x) < d x → G.graph.Adj x (p x) := by
      intro x hx
      rcases hp x with ⟨_, h⟩ | h
      · rw [h] at hx
        exact (lt_irrefl _ hx).elim
      exact h.1
    intro x y he
    rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hdir _ he
    · exact (hdir _ he).symm
  let A : WForest V := ⟨arrows p d, arrows_acyclic p d, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (edgeSet_mono hgraph he))⟩
  have reach : ∀ x, Close A x (c x) (d x) := by
    by_contra! hn
    let bad := Finset.univ.filter fun x => ¬ Close A x (c x) (d x)
    have hb : bad.Nonempty := by
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := bad.exists_min_image d hb
    apply (Finset.mem_filter.mp hx).2
    rcases hp x with ⟨he, _⟩ | ⟨_, hc, hlt, hw⟩
    · rw [← he]
      exact ⟨Walk.nil, by simp⟩
    have hr : Close A (p x) (c (p x)) (d (p x)) := by
      by_contra h
      exact hlt.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨w, hcost⟩ := hr
    rw [hc]
    have he : A.graph.Adj x (p x) := Or.inl ⟨rfl, hlt⟩
    refine ⟨.cons he w, ?_⟩
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl hcost).trans hw
  refine ⟨A, ⟨hgraph, fun _ _ => rfl⟩, ?_⟩
  intro x y h
  have hy := reach y
  rw [← heq x y h] at hy
  obtain ⟨p, hp⟩ := reach x
  obtain ⟨q, hq⟩ := hy
  exact through_root A ⟨p, hp.trans (hd x)⟩ ⟨q, hq.trans (hd y)⟩

end Forests

private theorem extend_tree {V : Type} (G : WGraph V) (A : WForest V)
    (hc : G.graph.Connected) (hs : A.IsSpanning G) :
    ∃ B : WForest V, B.graph.Preconnected ∧ B.IsSpanning G ∧ ∀ u v, B.dist u v ≤ A.dist u v := by
  obtain ⟨T, hAT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hs.1 A.acyclic
  let B : WForest V := ⟨T, ht.isAcyclic, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (SimpleGraph.edgeSet_mono hTG he))⟩
  refine ⟨B, ht.preconnected, ⟨hTG, fun _ _ => rfl⟩, ?_⟩
  intro u v
  refine le_iInf fun p => iInf_le_of_le (p.mapLe hAT) ?_
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => hs.2 e (p.edges_subset_edgeSet he))]

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (Δ : ℝ) (k : ℕ),
        0 < Δ → 0 < k → G.graph.Connected →
        (∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) ^ (1 - ((1 : ℝ) / k)) / (C * k)) (4 * (k : ℝ) - 2)) ∧
          (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) ^ (1 - ((1 : ℝ) / k)) / (C * k)) (4 * (k : ℝ) - 2)) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro V _ G Δ k hΔ hk hc
  let _ := hc.nonempty
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  let n : ℝ := Fintype.card V
  let q := n ^ ((1 : ℝ) / k)
  have hq : 0 < q := Real.rpow_pos_of_pos hn _
  have hsize : q ^ k = n := by
    unfold q
    rw [one_div, Real.rpow_inv_natCast_pow hn.le hk.ne']
  have hr : ∀ x, Touch G Δ x x := fun x => ⟨x, by simp [graph_self], by simp [graph_self]⟩
  have hs : ∀ x y, Touch G Δ x y → Touch G Δ y x := fun _ _ ⟨z, h, h'⟩ => ⟨z, h', h⟩
  obtain ⟨S, _, hbig, hLayer⟩ := phase _ hr hs k hk q hq Finset.univ (by
    rw [Finset.card_univ, hsize])
  rw [Finset.card_univ] at hbig
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcount : n ^ (1 - (1 : ℝ) / k) / (1 * k) ≤ S.card := by
    refine (div_le_self (Real.rpow_nonneg hn.le _) (by linarith)).trans ?_
    rw [Real.rpow_sub hn, Real.rpow_one]
    exact (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact hbig)
  obtain ⟨P, hrad, hcover⟩ := lift_layer G Δ hΔ hLayer
  obtain ⟨A, hspan, hd⟩ := strong_layer G P _ hrad
  obtain ⟨T, ht, hT, hle⟩ := extend_tree G A hc hspan
  have hclose : ∀ x ∈ S, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ →
      T.dist x y ≤ ENNReal.ofReal ((4 * k - 2) * Δ) := by
    intro x hx y hxy
    obtain ⟨B, hb, hm⟩ := hcover x hx
    have he := (P.part_eq_of_mem hb (hm x (by simp [graph_self]))).trans
      (P.part_eq_of_mem hb (hm y hxy)).symm
    refine ((hle x y).trans (hd _ _ he)).trans_eq ?_
    have hp : 0 ≤ (2 * (k : ℝ) - 1) * Δ := mul_nonneg (by linarith) hΔ.le
    rw [← ENNReal.ofReal_add hp hp]
    congr 1
    ring
  refine ⟨⟨T, hT, ht, S, hcount, fun x hx y hxy =>
    ⟨spanning_bound G T hT x y, hclose x hx y hxy⟩⟩, ?_⟩
  let H : HST V := {
    leaves := Set.univ
    ρ := fun x y => if x = y then 0 else ENNReal.ofReal Δ
    self := by simp
    symm := by intro x y; simp [eq_comm]
    ultra := by intro x _ y _ z _; split_ifs <;> first | exact bot_le | exact le_max_left _ _ | exact le_max_right _ _ | grind
    off := by simp }
  refine ⟨H, rfl, S, hcount, ?_⟩
  intro u _ v huv
  simp only [H]
  split
  next he => simp [he, graph_self]
  exact ⟨huv, ENNReal.ofReal_le_ofReal (by nlinarith)⟩
