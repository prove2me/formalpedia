-- Prove2me | solution 1 for CutwidthCircuitLB.appendix_A_cubic_cutwidth
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:43:31.614643+00:00
-- url     : https://prove2.me/submissions/272e1892-5ee8-469f-ba20-e701388b60a2

import Mathlib
import Definitions.hex_b4.hex_d1.Def_CutwidthCircuitLB_cutSize
import Definitions.hex_b8.hex_2b.Def_CutwidthCircuitLB_CutwidthLE
import Definitions.hex_91.hex_bb.Def_CutwidthCircuitLB_kappaE

namespace CutwidthCircuitLB.Dev49

open Classical
theorem mem_incidenceFinset {V : Type*} [Fintype V] {_ : DecidableEq V} {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {e : Sym2 V} : e ∈ G.incidenceFinset v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  simp [SimpleGraph.incidenceSet]

abbrev Layout (V : Type*) := V ≃ Fin (Nat.card V)

/-! ## ForMathlib/SimpleGraph.lean -/
section


/-!
# Cuts of simple graphs

`cutFinset S` is the set of edges of a finite simple graph with exactly one endpoint
in `S`. An upstreaming candidate.
-/



variable {W : Type*} (H : SimpleGraph W) [Fintype H.edgeSet]

open Classical in
/-- The edges of a simple graph with exactly one endpoint in `S`. -/
noncomputable def cutFinset (S : Finset W) : Finset (Sym2 W) :=
  H.edgeFinset.filter fun e => ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S

variable {H}

theorem mem_cutFinset {S : Finset W} {e : Sym2 W} :
    e ∈ cutFinset H S ↔ e ∈ H.edgeSet ∧ ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S := by
  simp [cutFinset, SimpleGraph.mem_edgeFinset]

theorem cutFinset_subset_edgeFinset (S : Finset W) : cutFinset H S ⊆ H.edgeFinset :=
  fun _ he => SimpleGraph.mem_edgeFinset.mpr (mem_cutFinset.mp he).1


end
/-! ## Layouts/Scores.lean -/
section


/-!
# Layouts from scores

Sorting the vertices by a real score gives a layout every prefix of which is a threshold set
of the score (`exists_key_of_score`). Which grid window a threshold falls in is decided by
`exists_grid_index`. Both are used to turn the per-threshold estimates of the Gaussian layouts
into bounds on every prefix cut.
-/



variable {V : Type*}

/-- Listing the vertices in increasing order of an injective key gives a layout that is
monotone in the key. -/
theorem Layout.exists_monotone [Finite V] {α : Type*} [LinearOrder α] {f : V → α}
    (hf : f.Injective) : ∃ π : Layout V, ∀ v w, f v ≤ f w → π v ≤ π w := by
  let := LinearOrder.lift' f hf
  have := Fintype.ofFinite V
  let e := (Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm).symm
  exact ⟨e.toEquiv, fun v w h => e.monotone h⟩

/-- A real number in `[a, a + M δ)` lies in one of the `M` grid windows
`[a + i δ, a + (i + 1) δ)`. -/
theorem exists_grid_index {a δ m : ℝ} (hδ : 0 < δ) {M : ℕ} (hlo : a ≤ m)
    (hhi : m < a + M * δ) : ∃ i < M, a + i * δ ≤ m ∧ m < a + (i + 1) * δ := by
  have hdiv : 0 ≤ (m - a) / δ := div_nonneg (by linarith) hδ.le
  have ht : a + ⌊(m - a) / δ⌋₊ * δ ≤ m := by
    have := (le_div_iff₀ hδ).mp (Nat.floor_le hdiv); linarith
  have ht' : m < a + (⌊(m - a) / δ⌋₊ + 1) * δ := by
    have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((m - a) / δ)); linarith
  refine ⟨⌊(m - a) / δ⌋₊, ?_, ht, ht'⟩
  by_contra! h
  have : (M : ℝ) * δ ≤ ⌊(m - a) / δ⌋₊ * δ := by gcongr
  linarith

/-- **Sorting by a score.** Ties broken by a fixed enumeration, the vertices get an injective
key every prefix `{v | key v < t}` of which is a threshold set: it is empty, or some `m` is at
least every score inside it and at most every score outside it. -/
theorem exists_key_of_score [Finite V] (score : V → ℝ) :
    ∃ key : V → ℕ, Function.Injective key ∧ ∀ t : ℕ, (∀ v, ¬ key v < t) ∨
      ∃ m : ℝ, (∀ v, key v < t → score v ≤ m) ∧ ∀ v, ¬ key v < t → m ≤ score v := by
  have := Fintype.ofFinite V
  let rank (v : V) : ℝ ×ₗ ℕ := toLex (score v, (Fintype.equivFin V v : ℕ))
  have hrank : Function.Injective rank := fun v w h =>
    (Fintype.equivFin V).injective (Fin.ext (congrArg (fun x => (ofLex x).2) h))
  obtain ⟨π, hπ⟩ := Layout.exists_monotone hrank
  refine ⟨fun v => π v, fun v w h => π.injective (Fin.ext h), fun t => ?_⟩
  have hmono (u : V) (hu : (π u : ℕ) < t) (v : V) (hv : ¬ (π v : ℕ) < t) :
      score u ≤ score v := by
    by_contra! h
    have hrev : rank v ≤ rank u := le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl h))
    exact hv (Nat.lt_of_le_of_lt (hπ v u hrev) hu)
  by_cases hne : (Finset.univ.filter fun v => (π v : ℕ) < t).Nonempty
  · obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image _ score hne
    rw [Finset.mem_filter] at hu₀
    exact Or.inr ⟨score u₀, fun v hv => hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩),
      fun v hv => hmono u₀ hu₀.2 v hv⟩
  · exact Or.inl fun v hv => hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩


end
/-! ## Layouts/Cubic.lean -/
section


/-!
# Layouts of cubic graphs

The graph-theoretic input to the lower bound is a layout bound for subcubic multigraphs,
`Proofs.LayoutBound 3 A`. Compressing a subcubic multigraph to its cubic core reduces it to
laying out simple cubic graphs (`Proofs.Layouts.CubicCompression`).

`CubicLayoutBound c` says that for every `ξ > 0`, every sufficiently large simple cubic graph on
`h` vertices has a layout, given as an injective vertex key, all of whose prefixes are crossed by
at most `(c + ξ) h + 2` edges. A cubic graph on `h` vertices has cycle rank `h/2 + 1`, which is
why a cubic coefficient `c` becomes the layout coefficient `2c`.
-/



/-- **The cubic layout bound** with coefficient `c`: for every `ξ > 0`, every simple cubic graph
on `h` vertices, for `h` large enough, has an injective vertex key all of whose prefixes
`{w | key w < t}` are crossed by at most `(c + ξ) h + 2` edges. -/
def CubicLayoutBound (c : ℝ) : Prop :=
  ∀ ξ > 0, ∃ N₀ : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj], H.IsRegularOfDegree 3 → N₀ < Fintype.card W →
    ∃ key : W → ℕ, Function.Injective key ∧ ∀ t : ℕ,
      ((cutFinset H (Finset.univ.filter fun w => key w < t)).card : ℝ) ≤
        (c + ξ) * Fintype.card W + 2


end
/-! ## Layouts/Median.lean -/
section


/-!
# Ordering a cubic graph by median edge scores

Give every edge of a cubic graph a real *score*. Each vertex has three incident edges, hence a
*median* score, and we list the vertices by their medians. This file bounds the cut of every
prefix of that list in terms of how the scores fall around a grid of thresholds
`a, a + δ, ..., a + M δ`. A vertex *straddles* a threshold `t` when one of its edges scores
below `t` and another at least `t`.

**The cut of a prefix** (`card_cutFinset_le`). Let `P` be a set of vertices whose medians are
all at most some `m`, while the medians outside `P` are all at least `m`. An edge leaving `P`
that scores below a threshold `t ≤ m` is charged to its endpoint outside `P`: that endpoint
has its median above the edge's score, so it is charged at most once. An edge scoring at least
a threshold `t' > m` is charged to its endpoint inside `P`, again at most once. If
`a + i δ ≤ m < a + (i + 1) δ`, every vertex charged in this way straddles `a + i δ` or is an
endpoint of an edge scoring in the window `[a + i δ, a + (i + 1) δ)`, so the cut has at most

`#(vertices straddling a + i δ) + 3 #(edges scoring in the window)`

edges. If `m` lies below the grid, or above it, the cut is at most three times the number of
edges in the lower, or upper, tail.

**The layout** (`exists_key_of_edgeScore`). Listing the vertices by median, with ties broken
arbitrarily, every prefix has the property above, so all prefix cuts are bounded at once.
-/



open Finset

variable {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The vertex `v` *straddles* the threshold `t`: an edge at `v` scores below `t` and another
scores at least `t`. -/
def EdgeStraddles (score : Sym2 W → ℝ) (t : ℝ) (v : W) : Prop :=
  ∃ e ∈ H.incidenceFinset v, score e < t ∧ ∃ e' ∈ H.incidenceFinset v, t ≤ score e'

noncomputable instance (score : Sym2 W → ℝ) (t : ℝ) : DecidablePred (EdgeStraddles H score t) :=
  fun _ => by unfold EdgeStraddles; infer_instance

/-- `m` is a *median* of the edge scores at `v`: at least two edges at `v` score at most `m`,
and at least two score at least `m`. -/
def IsMedian (score : Sym2 W → ℝ) (v : W) (m : ℝ) : Prop :=
  2 ≤ #{e ∈ H.incidenceFinset v | score e ≤ m} ∧ 2 ≤ #{e ∈ H.incidenceFinset v | m ≤ score e}

variable {H}

theorem card_incidenceFinset_of_regular (regular : H.IsRegularOfDegree 3) (v : W) :
    #(H.incidenceFinset v) = 3 := by
  rw [SimpleGraph.card_incidenceFinset_eq_degree, regular.degree_eq]

/-- Every vertex of a cubic graph has a median edge score. -/
theorem exists_isMedian (regular : H.IsRegularOfDegree 3) (score : Sym2 W → ℝ) (v : W) :
    ∃ m, IsMedian H score v m := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ :=
    card_eq_three.mp (card_incidenceFinset_of_regular regular v)
  rcases le_total (score a) (score b) with h | h <;>
    rcases le_total (score a) (score c) with h' | h' <;>
    rcases le_total (score b) (score c) with h'' | h'' <;>
    solve
      | refine ⟨score a, ?_⟩
        simp_all [IsMedian, filter_insert, filter_singleton]; split_ifs <;> simp_all
      | refine ⟨score b, ?_⟩
        simp_all [IsMedian, filter_insert, filter_singleton]; split_ifs <;> simp_all
      | refine ⟨score c, ?_⟩
        simp_all [IsMedian, filter_insert, filter_singleton]; split_ifs <;> simp_all

/-- At most one edge at a vertex scores above a median. -/
theorem IsMedian.card_lt_le_one (regular : H.IsRegularOfDegree 3) {score : Sym2 W → ℝ}
    {v : W} {m : ℝ} (h : IsMedian H score v m) :
    #{e ∈ H.incidenceFinset v | m < score e} ≤ 1 := by
  have := card_filter_add_card_filter_not (s := H.incidenceFinset v) (fun e => score e ≤ m)
  simp only [not_le, card_incidenceFinset_of_regular regular] at this
  grind [IsMedian]

/-- At most one edge at a vertex scores below a median. -/
theorem IsMedian.card_gt_le_one (regular : H.IsRegularOfDegree 3) {score : Sym2 W → ℝ}
    {v : W} {m : ℝ} (h : IsMedian H score v m) :
    #{e ∈ H.incidenceFinset v | score e < m} ≤ 1 := by
  have := card_filter_add_card_filter_not (s := H.incidenceFinset v) (fun e => m ≤ score e)
  simp only [not_le, card_incidenceFinset_of_regular regular] at this
  grind [IsMedian]

omit [Fintype W] in
/-- Edges each with an endpoint in `Q`, no two sharing such an endpoint, number at most `|Q|`. -/
theorem card_le_of_endpoints {C : Finset (Sym2 W)} {Q : Finset W}
    (hend : ∀ e ∈ C, ∃ v ∈ Q, v ∈ e)
    (huniq : ∀ v ∈ Q, ∀ e ∈ C, ∀ e' ∈ C, v ∈ e → v ∈ e' → e = e') : #C ≤ #Q := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  have : Nonempty W := ⟨(hend e₀ he₀).choose⟩
  choose! g hgQ hge using hend
  exact card_le_card_of_injOn g (fun e he => hgQ e he) fun e he e' he' h =>
    huniq (g e) (hgQ e he) e he e' he' (hge e he) (h ▸ hge e' he')

/-- The endpoints of a set of edges number at most twice the edges. -/
theorem card_endpoints_le (D : Finset (Sym2 W)) :
    #{w | ∃ e ∈ D, w ∈ e} ≤ 2 * #D := by
  calc _ = #(D.biUnion fun e => e.toFinset) := by
        congr 1; ext w; simp
    _ ≤ ∑ e ∈ D, #e.toFinset := card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := sum_le_sum fun e _ => by
        simp only [Sym2.card_toFinset]; split_ifs <;> norm_num
    _ = 2 * #D := by simp [Nat.mul_comm]

/-! ### The cut of a prefix -/

section Cut

variable {score : Sym2 W → ℝ} {med : W → ℝ} {P : Finset W} {m : ℝ}

/-- An edge leaving `P` is incident to its endpoints. -/
private theorem exists_endpoints {e : Sym2 W} (he : e ∈ cutFinset H P) :
    ∃ u v, e ∈ H.incidenceFinset u ∧ e ∈ H.incidenceFinset v ∧ u ∈ P ∧ v ∉ P := by
  obtain ⟨hedge, a, b, rfl, ha, hb⟩ := mem_cutFinset.mp he
  refine ⟨a, b, ?_, ?_, ha, hb⟩ <;>
    exact mem_incidenceFinset.mpr ⟨hedge, by simp⟩

/-- Edges leaving `P` that score below a threshold `t ≤ m` are no more than the vertices
outside `P` with an edge scoring below `t`. -/
theorem card_cut_lt_le (regular : H.IsRegularOfDegree 3)
    (hmed : ∀ v, IsMedian H score v (med v))
    (hPc : ∀ v ∉ P, m ≤ med v) {t : ℝ} (ht : t ≤ m) :
    #{e ∈ cutFinset H P | score e < t} ≤
      #{v | v ∉ P ∧ ∃ e ∈ H.incidenceFinset v, score e < t} := by
  refine card_le_of_endpoints (fun e he => ?_) fun v hv e he e' he' hve hve' => ?_
  · obtain ⟨he, hlt⟩ := mem_filter.mp he
    obtain ⟨_, v, _, hev, _, hv⟩ := exists_endpoints he
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv, e, hev, hlt⟩, (mem_incidenceFinset.mp
      hev).2⟩
  · -- Both edges score below the median of `v`, and at most one edge at `v` does.
    obtain ⟨hv, -⟩ := (mem_filter.mp hv).2
    have hmv := (hPc v hv)
    have hin : ∀ f ∈ ({e ∈ cutFinset H P | score e < t} : Finset _), v ∈ f →
        f ∈ ({f ∈ H.incidenceFinset v | score f < med v} : Finset _) := by
      simp only [mem_filter, mem_incidenceFinset]
      grind [mem_cutFinset, SimpleGraph.incidenceSet]
    exact card_le_one.mp ((hmed v).card_gt_le_one regular) e (hin e he hve) e' (hin e' he' hve')

/-- Edges leaving `P` that score at least a threshold `t > m` are no more than the vertices
inside `P` with an edge scoring at least `t`. -/
theorem card_cut_ge_le (regular : H.IsRegularOfDegree 3)
    (hmed : ∀ v, IsMedian H score v (med v))
    (hP : ∀ u ∈ P, med u ≤ m) {t : ℝ} (ht : m < t) :
    #{e ∈ cutFinset H P | t ≤ score e} ≤
      #{u | u ∈ P ∧ ∃ e ∈ H.incidenceFinset u, t ≤ score e} := by
  refine card_le_of_endpoints (fun e he => ?_) fun u hu e he e' he' hue hue' => ?_
  · obtain ⟨he, hge⟩ := mem_filter.mp he
    obtain ⟨u, _, heu, _, hu, _⟩ := exists_endpoints he
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu, e, heu, hge⟩, (mem_incidenceFinset.mp
      heu).2⟩
  · -- Both edges score above the median of `u`, and at most one edge at `u` does.
    obtain ⟨hu, -⟩ := (mem_filter.mp hu).2
    have hmu := hP u hu
    have hin : ∀ f ∈ ({e ∈ cutFinset H P | t ≤ score e} : Finset _), u ∈ f →
        f ∈ ({f ∈ H.incidenceFinset u | med u < score f} : Finset _) := by
      simp only [mem_filter, mem_incidenceFinset]
      grind [mem_cutFinset, SimpleGraph.incidenceSet]
    exact card_le_one.mp ((hmed u).card_lt_le_one regular) e (hin e he hue) e' (hin e' he' hue')

/-- A vertex has an edge scoring at most its median. -/
private theorem exists_le_med (hmed : ∀ v, IsMedian H score v (med v)) (v : W) :
    ∃ e ∈ H.incidenceFinset v, score e ≤ med v := by
  simpa only [filter_nonempty_iff] using card_pos.mp (lt_of_lt_of_le two_pos (hmed v).1)

/-- A vertex has an edge scoring at least its median. -/
private theorem exists_ge_med (hmed : ∀ v, IsMedian H score v (med v)) (v : W) :
    ∃ e ∈ H.incidenceFinset v, med v ≤ score e := by
  simpa only [filter_nonempty_iff] using card_pos.mp (lt_of_lt_of_le two_pos (hmed v).2)

/-- **The cut of a prefix.** Let `P` have all medians at most `m` and all medians outside it at
least `m`. If the edges in each tail, and the straddling vertices and window edges at every
grid threshold, are few, then few edges leave `P`. -/
theorem card_cutFinset_le (regular : H.IsRegularOfDegree 3)
    (hmed : ∀ v, IsMedian H score v (med v)) (hP : ∀ u ∈ P, med u ≤ m)
    (hPc : ∀ v ∉ P, m ≤ med v) {a δ : ℝ} (hδ : 0 < δ) (M : ℕ) {B : ℝ}
    (low : 3 * (#{e ∈ H.edgeFinset | score e < a} : ℝ) ≤ B)
    (high : 3 * (#{e ∈ H.edgeFinset | a + M * δ ≤ score e} : ℝ) ≤ B)
    (mid : ∀ i < M, (#{v | EdgeStraddles H score (a + i * δ) v} : ℝ) +
      3 * (#{e ∈ H.edgeFinset | a + i * δ ≤ score e ∧ score e < a + (i + 1) * δ} : ℝ) ≤ B) :
    (#(cutFinset H P) : ℝ) ≤ B := by
  classical
  have hcut : cutFinset H P ⊆ H.edgeFinset := cutFinset_subset_edgeFinset P
  -- Split the cut at two thresholds `t ≤ t'`.
  have hsplit : ∀ {t t' : ℝ}, t ≤ t' → #(cutFinset H P) ≤
      #{e ∈ cutFinset H P | score e < t} +
        #{e ∈ cutFinset H P | t ≤ score e ∧ score e < t'} +
        #{e ∈ cutFinset H P | t' ≤ score e} := by
    intro t t' htt'
    calc #(cutFinset H P)
        ≤ #({e ∈ cutFinset H P | score e < t} ∪
            {e ∈ cutFinset H P | t ≤ score e ∧ score e < t'} ∪
            {e ∈ cutFinset H P | t' ≤ score e}) := by
          refine card_le_card fun e he => ?_
          simp only [mem_union, mem_filter]
          grind
      _ ≤ _ := (card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)
  -- The edges of a filtered cut lie among the edges of the graph.
  have hsub : ∀ p : Sym2 W → Prop, [DecidablePred p] →
      #{e ∈ cutFinset H P | p e} ≤ #{e ∈ H.edgeFinset | p e} :=
    fun p _ => card_le_card (filter_subset_filter _ hcut)
  set top := a + M * δ
  rcases lt_or_ge m a with hlow | hge
  · -- Below the grid: every vertex of `P` charged by an upper edge is an endpoint of a low edge.
    have hU : #{u | u ∈ P ∧ ∃ e ∈ H.incidenceFinset u, a ≤ score e} ≤
        #{w | ∃ e ∈ ({e ∈ H.edgeFinset | score e < a} : Finset _), w ∈ e} := by
      refine card_le_card fun u hu => ?_
      obtain ⟨hu, -⟩ := (mem_filter.mp hu).2
      obtain ⟨e, he, hle⟩ := exists_le_med hmed u
      have he' := mem_incidenceFinset.mp he
      exact mem_filter.mpr ⟨mem_univ _, e, mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he'.1,
        by linarith [hP u hu]⟩, he'.2⟩
    have hsplit' := hsplit (le_refl a)
    have hge := card_cut_ge_le regular hmed hP hlow
    have hend := card_endpoints_le ({e ∈ H.edgeFinset | score e < a} : Finset _)
    have hlow' := hsub (fun e => score e < a)
    have hmid : #{e ∈ cutFinset H P | a ≤ score e ∧ score e < a} = 0 := by
      simp
    have hnat : #(cutFinset H P) ≤ 3 * #{e ∈ H.edgeFinset | score e < a} := by lia
    exact (by exact_mod_cast hnat : (#(cutFinset H P) : ℝ) ≤ _).trans low
  rcases le_or_gt top m with htop | hlt
  · -- Above the grid: every vertex outside `P` charged by a lower edge is an endpoint of a high
    -- edge.
    have hV : #{v | v ∉ P ∧ ∃ e ∈ H.incidenceFinset v, score e < top} ≤
        #{w | ∃ e ∈ ({e ∈ H.edgeFinset | top ≤ score e} : Finset _), w ∈ e} := by
      refine card_le_card fun v hv => ?_
      obtain ⟨hv, -⟩ := (mem_filter.mp hv).2
      obtain ⟨e, he, hge⟩ := exists_ge_med hmed v
      have he' := mem_incidenceFinset.mp he
      exact mem_filter.mpr ⟨mem_univ _, e, mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he'.1,
        by linarith [hPc v hv]⟩, he'.2⟩
    have hsplit' := hsplit (le_refl top)
    have hlt' := card_cut_lt_le regular hmed hPc htop
    have hend := card_endpoints_le ({e ∈ H.edgeFinset | top ≤ score e} : Finset _)
    have hhigh' := hsub (fun e => top ≤ score e)
    have hmid : #{e ∈ cutFinset H P | top ≤ score e ∧ score e < top} = 0 := by
      simp
    have hnat : #(cutFinset H P) ≤ 3 * #{e ∈ H.edgeFinset | top ≤ score e} := by lia
    exact (by exact_mod_cast hnat : (#(cutFinset H P) : ℝ) ≤ _).trans high
  -- Inside the grid: `t = a + i δ ≤ m < a + (i + 1) δ`.
  obtain ⟨i, hiM, ht, ht'⟩ := exists_grid_index hδ (M := M) hge hlt
  set t := a + i * δ
  set t' := a + (i + 1) * δ
  set window : Finset (Sym2 W) := {e ∈ H.edgeFinset | t ≤ score e ∧ score e < t'}
  set S : Finset W := {v | EdgeStraddles H score t v}
  -- Charged vertices outside `P` straddle `t`.
  have hV : #{v | v ∉ P ∧ ∃ e ∈ H.incidenceFinset v, score e < t} ≤ #(S.filter (· ∉ P)) := by
    refine card_le_card fun v hv => ?_
    obtain ⟨hv, e, he, hlt⟩ := (mem_filter.mp hv).2
    obtain ⟨e', he', hge⟩ := exists_ge_med hmed v
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e, he, hlt, e', he',
      by linarith [hPc v hv]⟩, hv⟩
  -- Charged vertices inside `P` straddle `t` or are endpoints of window edges.
  have hU : #{u | u ∈ P ∧ ∃ e ∈ H.incidenceFinset u, t' ≤ score e} ≤
      #(S.filter (· ∈ P)) + #{w | ∃ e ∈ window, w ∈ e} := by
    refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    obtain ⟨hu, e, he, hge⟩ := (mem_filter.mp hu).2
    obtain ⟨f, hf, hfle⟩ := exists_le_med hmed u
    have hmu := hP u hu
    by_cases hlow : score f < t
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, f, hf, hlow, e, he, by linarith⟩, hu⟩)
    · have hf2 := mem_incidenceFinset.mp hf
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, f, mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hf2.1, not_lt.mp hlow, by linarith⟩, hf2.2⟩)
  have hsplit' := hsplit (show t ≤ t' by linarith)
  have hlt' := card_cut_lt_le regular hmed hPc ht
  have hge' := card_cut_ge_le regular hmed hP ht'
  have hend := card_endpoints_le window
  have hwin := hsub (fun e => t ≤ score e ∧ score e < t')
  have hS := card_filter_add_card_filter_not (s := S) (· ∈ P)
  have hnat : #(cutFinset H P) ≤ #S + 3 * #window := by
    simp only [window] at *
    lia
  calc (#(cutFinset H P) : ℝ) ≤ #S + 3 * #window := by exact_mod_cast hnat
    _ ≤ B := mid i hiM

end Cut

/-! ### The layout -/

/-- **The median layout.** Score the edges of a cubic graph and fix a grid
`a, a + δ, ..., a + M δ`. If three times the edges in each tail, and the vertices straddling
each grid threshold plus three times the edges scoring in the following window, are at most
`B`, then listing the vertices by median score gives a layout all of whose prefixes are crossed
by at most `B` edges. -/
theorem exists_key_of_edgeScore (regular : H.IsRegularOfDegree 3) (score : Sym2 W → ℝ)
    {a δ : ℝ} (hδ : 0 < δ) (M : ℕ) {B : ℝ}
    (low : 3 * (#{e ∈ H.edgeFinset | score e < a} : ℝ) ≤ B)
    (high : 3 * (#{e ∈ H.edgeFinset | a + M * δ ≤ score e} : ℝ) ≤ B)
    (mid : ∀ i < M, (#{v | EdgeStraddles H score (a + i * δ) v} : ℝ) +
      3 * (#{e ∈ H.edgeFinset | a + i * δ ≤ score e ∧ score e < a + (i + 1) * δ} : ℝ) ≤ B) :
    ∃ key : W → ℕ, Function.Injective key ∧
      ∀ t : ℕ, (#(cutFinset H {w | key w < t}) : ℝ) ≤ B := by
  choose med hmed using exists_isMedian regular score
  -- List the vertices by median, breaking ties by a fixed enumeration.
  obtain ⟨key, hinj, hkey⟩ := exists_key_of_score med
  refine ⟨key, hinj, fun t => ?_⟩
  rcases hkey t with hempty | ⟨m, hP, hPc⟩
  · have hB : (0 : ℝ) ≤ B := le_trans (by positivity) low
    have : ({w | key w < t} : Finset W) = ∅ := filter_eq_empty_iff.mpr fun w _ => hempty w
    simpa [this, cutFinset] using hB
  · exact card_cutFinset_le regular hmed (P := {w | key w < t}) (m := m)
      (fun v hv => hP v (mem_filter.mp hv).2)
      (fun v hv => hPc v fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)) hδ M low high mid


end
/-! ## Layouts/Kernel.lean -/
section


/-!
# The truncated distance kernel

Fix a graph `H`, a ratio `q` and a radius `R`. The *kernel row* of a vertex `v` is the vector
`z ↦ q ^ dist(v, z)`, cut off to `0` outside the ball of radius `R` around `v`. The *unit kernel
row* divides it by its Euclidean norm. Distances are extended distances, so an unreachable vertex
lies in no sphere or ball and receives `0`. The row of `v` has entry `q ^ 0 = 1` at `v`, so its
norm is at least one.

In a graph of maximum degree `D`:

* **Growth** (`card_sphere_le_degree`, `card_ball_le_degree`). The sphere of radius `d` has at
  most `D (D - 1) ^ d` vertices. A vertex at distance `d + 1` has a neighbour at distance `d`,
  the penultimate vertex of a shortest walk; so a vertex at positive distance `d` has at most
  `D - 1` neighbours at distance `d + 1`. The ball of radius `r` has at most `D ^ (r + 1)`.
* **Correlation** (`sum_kernel_mul_ge_degree`, `sum_unitKernel_mul_ge_degree`). For adjacent
  `u` and `v` the distances from `u` and from `v` to any vertex differ by at most one. Where
  both rows are nonzero their entries `a, b` are equal or differ by the factor `q`, and in
  either case `a b ≥ κ (a ^ 2 + b ^ 2) / 2` with `κ = 2q / (1 + q ^ 2) ≤ 1`. Where exactly one
  row is nonzero the vertex lies on a truncation sphere of radius `R`, and the growth bound
  charges these vertices at most `D ((D - 1) q ^ 2) ^ R` in total. Dividing by the norms, for
  `q ≥ 0` the unit rows of adjacent vertices have inner product at least
  `κ - D ((D - 1) q ^ 2) ^ R`.

The ball lemmas `ball_subset_ball_of_adj` and `mem_ball_of_not_disjoint` bound the vertices on
which a row, or a pair of rows, depends.

`sum_unitKernel_mul_ge` restates the correlation bound in maximum degree three, where the
error is `3 (2 q ^ 2) ^ R`.
-/


namespace Gaussian

section General

variable {W : Type} (H : SimpleGraph W)

/-- The truncated distance kernel: `q ^ dist(v, z)` when the extended distance from `v` to `z`
is at most `R`, and `0` otherwise. -/
noncomputable def kernel (q : ℝ) (R : ℕ) (v z : W) : ℝ :=
  if H.edist v z ≤ R then q ^ H.dist v z else 0

/-- The kernel row of `v` takes the value `1` at `v`. -/
theorem kernel_self (q : ℝ) (R : ℕ) (v : W) : kernel H q R v v = 1 := by
  simp [kernel]

/-- Adjacent vertices have extended distances to any vertex differing by at most one. -/
private theorem edist_le_edist_add_one {u v : W} (huv : H.Adj u v) (z : W) :
    H.edist u z ≤ H.edist v z + 1 :=
  calc H.edist u z ≤ H.edist u v + H.edist v z := SimpleGraph.edist_triangle
    _ = H.edist v z + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr huv, add_comm]

/-- A bounded extended distance is the cast of the natural distance. -/
private theorem edist_eq_dist_of_le {v z : W} {n : ℕ} (h : H.edist v z ≤ n) :
    H.edist v z = H.dist v z :=
  (SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)).coe_dist_eq_edist.symm

/-- A vertex at distance `k + 1` has a neighbour at distance `k`. -/
private theorem exists_adj_edist_eq {v z : W} {k : ℕ} (h : H.edist v z = (k + 1 : ℕ)) :
    ∃ w, H.Adj w z ∧ H.edist v w = k := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (SimpleGraph.edist_comm.trans h)
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj p =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
    have hle : H.edist v w ≤ k := SimpleGraph.edist_comm.trans_le (hp ▸ SimpleGraph.edist_le p)
    refine ⟨w, hadj.symm, le_antisymm hle ?_⟩
    have htri : H.edist v z ≤ H.edist v w + 1 := by
      simpa only [SimpleGraph.edist_comm (u := v)] using edist_le_edist_add_one H hadj v
    obtain ⟨n, hn, -⟩ := ENat.le_natCast_iff.mp hle
    rw [h, hn] at htri
    rw [hn]
    have : k + 1 ≤ n + 1 := by exact_mod_cast htri
    exact_mod_cast (by lia : k ≤ n)

/-- `κ = 2q / (1 + q ^ 2)` is at most one. -/
private theorem kappa_le_one (q : ℝ) : 2 * q / (1 + q ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (q - 1)]

/-- Entries differing by the factor `q` meet the correlation bound with equality. -/
private theorem kappa_mul_sq_add_sq (q x : ℝ) :
    2 * q / (1 + q ^ 2) * (x ^ 2 + (x * q) ^ 2) / 2 = x * (x * q) := by
  field_simp

/-- **Pointwise defect.** For adjacent `u` and `v`, the kernel entries at `z` fall short of `κ`
times their mean square only on the truncation spheres. -/
private theorem kernel_defect_le {q : ℝ} (R : ℕ) {u v : W} (huv : H.Adj u v) (z : W) :
    2 * q / (1 + q ^ 2) * (kernel H q R u z ^ 2 + kernel H q R v z ^ 2) / 2 -
        kernel H q R u z * kernel H q R v z ≤
      (q ^ 2) ^ R / 2 *
        ((if H.edist u z = R then 1 else 0) + (if H.edist v z = R then 1 else 0)) := by
  wlog huvz : H.edist u z ≤ H.edist v z generalizing u v
  · linarith [this huv.symm (le_of_not_ge huvz)]
  have hκ := kappa_le_one q
  have hIv : (0 : ℝ) ≤ if H.edist v z = R then 1 else 0 := by split_ifs <;> norm_num
  have hRHS : 0 ≤ (q ^ 2) ^ R / 2 *
      ((if H.edist u z = R then 1 else 0) + (if H.edist v z = R then 1 else 0)) := by
    split_ifs <;> positivity
  have h := edist_le_edist_add_one H huv.symm z
  unfold kernel
  by_cases hv : H.edist v z ≤ R
  · -- Both entries are nonzero: the distances are equal or differ by one.
    have hu := huvz.trans hv
    rw [if_pos hu, if_pos hv]
    refine le_trans ?_ hRHS
    rw [edist_eq_dist_of_le H hu, edist_eq_dist_of_le H hv] at huvz h
    have h1 : H.dist u z ≤ H.dist v z := by exact_mod_cast huvz
    have h2 : H.dist v z ≤ H.dist u z + 1 := by exact_mod_cast h
    rcases (by lia : H.dist v z = H.dist u z ∨ H.dist v z = H.dist u z + 1) with h | h
    · rw [h]
      nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg (q ^ H.dist u z))]
    · rw [h, pow_succ q (H.dist u z)]
      linarith [kappa_mul_sq_add_sq q (q ^ H.dist u z)]
  rw [if_neg hv]
  by_cases hu : H.edist u z ≤ R
  · -- Only the entry of `u` is nonzero, so `z` lies on the sphere of radius `R` around `u`.
    have hd := edist_eq_dist_of_le H hu
    rw [hd] at h hu ⊢
    have hR : H.dist u z = R := by
      have hlt : R < H.dist u z + 1 := by exact_mod_cast (lt_of_not_ge hv).trans_le h
      have hle : H.dist u z ≤ R := by exact_mod_cast hu
      lia
    rw [hR, if_pos le_rfl, if_pos rfl, ← pow_mul, mul_comm R 2, pow_mul]
    have hP : 0 ≤ (q ^ 2) ^ R := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hκ hP, mul_nonneg hP hIv]
  · rw [if_neg hu]
    simpa using hRHS

variable [Fintype W]

/-- The vertices at extended distance exactly `d` from `v`. -/
noncomputable def sphere (v : W) (d : ℕ) : Finset W :=
  Finset.univ.filter fun z => H.edist v z = d

/-- The vertices at extended distance at most `r` from `v`. -/
noncomputable def ball (v : W) (r : ℕ) : Finset W :=
  Finset.univ.filter fun z => H.edist v z ≤ r

/-- The kernel row of `v` divided by its Euclidean norm. -/
noncomputable def unitKernel (q : ℝ) (R : ℕ) (v z : W) : ℝ :=
  kernel H q R v z / Real.sqrt (∑ y, kernel H q R v y ^ 2)

end General

section Finite

variable {W : Type} [Fintype W] (H : SimpleGraph W)

@[simp]
theorem mem_sphere {v z : W} {d : ℕ} : z ∈ sphere H v d ↔ H.edist v z = d := by
  simp [sphere]

@[simp]
theorem mem_ball {v z : W} {r : ℕ} : z ∈ ball H v r ↔ H.edist v z ≤ r := by
  simp [ball]

theorem ball_mono (v : W) {r r' : ℕ} (h : r ≤ r') : ball H v r ⊆ ball H v r' :=
  fun _ hz => (mem_ball H).mpr (((mem_ball H).mp hz).trans (by exact_mod_cast h))

theorem sphere_zero (v : W) : sphere H v 0 = {v} := by
  ext z
  rw [mem_sphere, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton, eq_comm]

theorem ball_zero (v : W) : ball H v 0 = {v} := by
  ext z
  rw [mem_ball, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- The ball around a neighbour lies in the ball of one larger radius. -/
theorem ball_subset_ball_of_adj {u v : W} (h : H.Adj u v) (R : ℕ) :
    ball H v R ⊆ ball H u (R + 1) := by
  intro z hz
  rw [mem_ball] at hz ⊢
  calc H.edist u z ≤ H.edist v z + 1 := edist_le_edist_add_one H h z
    _ ≤ R + 1 := by gcongr
    _ = ((R + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Overlapping balls have centres within the sum of their radii. -/
theorem mem_ball_of_not_disjoint {a b : W} {r r' : ℕ}
    (h : ¬ Disjoint (ball H a r) (ball H b r')) : b ∈ ball H a (r + r') := by
  obtain ⟨z, hza, hzb⟩ := Finset.not_disjoint_iff.mp h
  rw [mem_ball] at hza hzb ⊢
  calc H.edist a b ≤ H.edist a z + H.edist z b := SimpleGraph.edist_triangle
    _ ≤ r + r' := by rw [SimpleGraph.edist_comm (u := z)]; exact add_le_add hza hzb
    _ = ((r + r' : ℕ) : ℕ∞) := by push_cast; rfl

/-- The kernel row of `v` vanishes outside the ball of radius `R`. -/
theorem kernel_eq_zero_of_notMem_ball {q : ℝ} {R : ℕ} {v z : W} (h : z ∉ ball H v R) :
    kernel H q R v z = 0 := by
  rw [mem_ball] at h
  simp [kernel, h]

/-- Every kernel row has squared norm at least one. -/
theorem one_le_sum_kernel_sq {q : ℝ} (R : ℕ) (v : W) : 1 ≤ ∑ z, kernel H q R v z ^ 2 :=
  calc (1 : ℝ) = kernel H q R v v ^ 2 := by rw [kernel_self, one_pow]
    _ ≤ ∑ z, kernel H q R v z ^ 2 :=
      Finset.single_le_sum (f := fun z => kernel H q R v z ^ 2) (fun z _ => sq_nonneg _)
        (Finset.mem_univ v)

/-- The unit kernel row has norm one. -/
theorem sum_unitKernel_sq (q : ℝ) (R : ℕ) (v : W) : ∑ z, unitKernel H q R v z ^ 2 = 1 := by
  have hA : 1 ≤ ∑ y, kernel H q R v y ^ 2 := one_le_sum_kernel_sq H R v
  simp only [unitKernel, div_pow, ← Finset.sum_div]
  rw [Real.sq_sqrt (by linarith), div_self (by linarith)]

/-- The unit kernel row of `v` vanishes outside the ball of radius `R`. -/
theorem unitKernel_eq_zero_of_notMem_ball {q : ℝ} {R : ℕ} {v z : W} (h : z ∉ ball H v R) :
    unitKernel H q R v z = 0 := by
  rw [unitKernel, kernel_eq_zero_of_notMem_ball H h, zero_div]

variable [DecidableRel H.Adj]

/-- A vertex at positive distance has a neighbour one step closer, leaving at most
`D - 1` neighbours one step farther. -/
private theorem card_filter_neighborFinset_le {D : ℕ} (degree : ∀ v, H.degree v ≤ D)
    {v w : W} {d : ℕ}
    (hw : H.edist v w = (d + 1 : ℕ)) :
    ((H.neighborFinset w).filter fun y => H.edist v y = (d + 1 + 1 : ℕ)).card ≤ D - 1 := by
  classical
  obtain ⟨p, hpw, hp⟩ := exists_adj_edist_eq H hw
  have hsub : ((H.neighborFinset w).filter fun y => H.edist v y = (d + 1 + 1 : ℕ)) ⊆
      (H.neighborFinset w).erase p := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_erase.mpr ⟨?_, hy.1⟩
    rintro rfl
    have : d = d + 1 + 1 := by exact_mod_cast hp.symm.trans hy.2
    lia
  calc _ ≤ ((H.neighborFinset w).erase p).card := Finset.card_le_card hsub
    _ = H.degree w - 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w p).mpr hpw.symm),
        H.card_neighborFinset_eq_degree]
    _ ≤ D - 1 := Nat.sub_le_sub_right (degree w) 1

/-- Every vertex of the sphere of radius `d + 1` is a neighbour of a vertex of the sphere of
radius `d`. -/
private theorem card_sphere_succ_le_sum (v : W) (d : ℕ) :
    (sphere H v (d + 1)).card ≤ ∑ w ∈ sphere H v d,
      ((H.neighborFinset w).filter fun y => H.edist v y = (d + 1 : ℕ)).card := by
  classical
  refine (Finset.card_le_card fun z hz => ?_).trans Finset.card_biUnion_le
  obtain ⟨w, hwz, hw⟩ := exists_adj_edist_eq H ((mem_sphere H).mp hz)
  exact Finset.mem_biUnion.mpr ⟨w, (mem_sphere H).mpr hw,
    Finset.mem_filter.mpr ⟨(H.mem_neighborFinset w z).mpr hwz, (mem_sphere H).mp hz⟩⟩

/-- In maximum degree `D`, the sphere of radius `d + 1` has at most
`D * (D - 1) ^ d` vertices. -/
theorem card_sphere_succ_le_degree {D : ℕ} (degree : ∀ v, H.degree v ≤ D) (v : W) (d : ℕ) :
    (sphere H v (d + 1)).card ≤ D * (D - 1) ^ d := by
  induction d with
  | zero =>
    refine (card_sphere_succ_le_sum H v 0).trans ?_
    rw [sphere_zero, Finset.sum_singleton, pow_zero, mul_one]
    exact (Finset.card_filter_le _ _).trans ((H.card_neighborFinset_eq_degree v).trans_le
      (degree v))
  | succ d ih =>
    refine (card_sphere_succ_le_sum H v (d + 1)).trans ?_
    calc _ ≤ ∑ _w ∈ sphere H v (d + 1), (D - 1) := Finset.sum_le_sum fun w hw =>
          card_filter_neighborFinset_le H degree ((mem_sphere H).mp hw)
      _ = (D - 1) * (sphere H v (d + 1)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (D - 1) * (D * (D - 1) ^ d) := Nat.mul_le_mul_left _ ih
      _ = D * (D - 1) ^ (d + 1) := by ring

/-- In maximum degree `D ≥ 2`, the sphere of radius `d` has at most `D (D - 1) ^ d` vertices. -/
theorem card_sphere_le_degree {D : ℕ} (hD : 2 ≤ D) (degree : ∀ v, H.degree v ≤ D)
    (v : W) (d : ℕ) : (sphere H v d).card ≤ D * (D - 1) ^ d := by
  cases d with
  | zero => simpa [sphere_zero] using (by lia : 1 ≤ D)
  | succ d =>
    refine (card_sphere_succ_le_degree H degree v d).trans ?_
    rw [pow_succ, ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by lia)

/-- In maximum degree `D ≥ 2`, the ball of radius `r` has at most `D ^ (r + 1)` vertices. -/
theorem card_ball_le_degree {D : ℕ} (hD : 2 ≤ D) (degree : ∀ v, H.degree v ≤ D)
    (v : W) (r : ℕ) : (ball H v r).card ≤ D ^ (r + 1) := by
  induction r with
  | zero => simpa [ball_zero] using (by lia : 1 ≤ D)
  | succ r ih =>
    classical
    have hsub : ball H v (r + 1) ⊆ ball H v r ∪ sphere H v (r + 1) := by
      intro z hz
      rw [mem_ball] at hz
      rw [Finset.mem_union, mem_ball, mem_sphere]
      obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.mp hz
      rw [hn]
      rcases Nat.lt_or_ge n (r + 1) with h | h
      · exact Or.inl (by exact_mod_cast (by lia : n ≤ r))
      · exact Or.inr (by rw [show n = r + 1 by lia])
    calc (ball H v (r + 1)).card
        ≤ (ball H v r).card + (sphere H v (r + 1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ D ^ (r + 1) + D * (D - 1) ^ r := add_le_add ih (card_sphere_succ_le_degree H degree v r)
      _ ≤ D ^ (r + 1) + D * D ^ r :=
          Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.sub_le D 1) r)) _
      _ = 2 * D ^ (r + 1) := by ring
      _ ≤ D * D ^ (r + 1) := Nat.mul_le_mul_right _ hD
      _ = D ^ (r + 1 + 1) := by ring

/-- **Pointwise correlation inequality, summed.** For adjacent vertices the kernel rows have
inner product at least `κ` times the mean of their squared norms, up to the truncation
boundary, where `κ = 2q/(1+q^2)`. -/
theorem sum_kernel_mul_ge_degree {D : ℕ} (hD : 2 ≤ D) (degree : ∀ v, H.degree v ≤ D)
    (q : ℝ) (R : ℕ) {u v : W}
    (huv : H.Adj u v) :
    2 * q / (1 + q ^ 2) * ((∑ z, kernel H q R u z ^ 2) + ∑ z, kernel H q R v z ^ 2) / 2 -
        D * ((D - 1 : ℕ) * q ^ 2) ^ R ≤ ∑ z, kernel H q R u z * kernel H q R v z := by
  have hsum : 2 * q / (1 + q ^ 2) *
        ((∑ z, kernel H q R u z ^ 2) + ∑ z, kernel H q R v z ^ 2) / 2 -
        ∑ z, kernel H q R u z * kernel H q R v z =
      ∑ z, (2 * q / (1 + q ^ 2) * (kernel H q R u z ^ 2 + kernel H q R v z ^ 2) / 2 -
        kernel H q R u z * kernel H q R v z) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hle := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    kernel_defect_le H (q := q) R huv z
  have hcount : ∑ z, (q ^ 2) ^ R / 2 *
        ((if H.edist u z = R then (1 : ℝ) else 0) + (if H.edist v z = R then 1 else 0)) =
      (q ^ 2) ^ R / 2 * (((sphere H u R).card : ℝ) + (sphere H v R).card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    rfl
  have hu : ((sphere H u R).card : ℝ) ≤ D * (D - 1 : ℕ) ^ R := by
    exact_mod_cast card_sphere_le_degree H hD degree u R
  have hv : ((sphere H v R).card : ℝ) ≤ D * (D - 1 : ℕ) ^ R := by
    exact_mod_cast card_sphere_le_degree H hD degree v R
  have hP : 0 ≤ (q ^ 2) ^ R := by positivity
  have hbound : (q ^ 2) ^ R / 2 * (((sphere H u R).card : ℝ) + (sphere H v R).card) ≤
      D * ((D - 1 : ℕ) * q ^ 2) ^ R := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hu hv) hP]
  linarith

/-- **Correlation of adjacent rows.** For a nonnegative ratio `q`, the unit kernel rows of
adjacent vertices have inner product at least `2q/(1+q^2) - D ((D-1)q^2)^R`. -/
theorem sum_unitKernel_mul_ge_degree {D : ℕ} (hD : 2 ≤ D) (degree : ∀ v, H.degree v ≤ D)
    {q : ℝ} (hq0 : 0 ≤ q) (R : ℕ)
    {u v : W} (huv : H.Adj u v) :
    2 * q / (1 + q ^ 2) - D * ((D - 1 : ℕ) * q ^ 2) ^ R ≤
      ∑ z, unitKernel H q R u z * unitKernel H q R v z := by
  simp only [unitKernel, div_mul_div_comm, ← Finset.sum_div]
  have hC := sum_kernel_mul_ge_degree H hD degree q R huv
  have hA := one_le_sum_kernel_sq H (q := q) R u
  have hB := one_le_sum_kernel_sq H (q := q) R v
  generalize ∑ z, kernel H q R u z * kernel H q R v z = C at hC ⊢
  generalize ∑ z, kernel H q R u z ^ 2 = A at hA hC ⊢
  generalize ∑ z, kernel H q R v z ^ 2 = B at hB hC ⊢
  have hκ : 0 ≤ 2 * q / (1 + q ^ 2) := by positivity
  have he : 0 ≤ (D : ℝ) * ((D - 1 : ℕ) * q ^ 2) ^ R := by positivity
  have hs : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr hA
  have ht : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (by linarith)
  have htB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hamgm : 2 * (Real.sqrt A * Real.sqrt B) ≤ A + B := by
    nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
  have h1 : 1 ≤ Real.sqrt A * Real.sqrt B := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  -- By AM-GM, `κ (A + B) / 2 ≥ κ √A √B`, and `√A √B ≥ 1` absorbs the error term.
  nlinarith [mul_le_mul_of_nonneg_left hamgm hκ, mul_le_mul_of_nonneg_left h1 he]

/-- **Correlation of adjacent rows in maximum degree three.** For `q ≥ 0`, the unit kernel
rows of adjacent vertices have inner product at least `2q/(1+q^2) - 3 (2q^2)^R`. -/
theorem sum_unitKernel_mul_ge (degree : ∀ v, H.degree v ≤ 3) {q : ℝ} (hq0 : 0 ≤ q) (R : ℕ)
    {u v : W} (huv : H.Adj u v) :
    2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R ≤
      ∑ z, unitKernel H q R u z * unitKernel H q R v z := by
  simpa using sum_unitKernel_mul_ge_degree H (by norm_num : 2 ≤ 3) degree hq0 R huv

end Finite

end Gaussian

end
/-! ## Layouts/Probability.lean -/
section


/-!
# Gaussian forms and threshold crossings

The sample space of the Gaussian layout is `ι → ℝ` with independent standard Gaussian
coordinates (`gaussPi ι`). A coefficient vector `α` gives the score
`form α ω = ∑ i, α i * ω i`, and `Between t x y` says that the threshold `t` separates the
scores `x` and `y`, the lower one strictly below `t`. In the vertex-score layouts of
`Proofs.Layouts.VertexGaussian`, an edge crosses `t` exactly when `t` separates the scores of
its endpoints. In median edge-score layouts, a vertex straddles `t` when two of its incident
edge scores lie on opposite sides.

Under `gaussPi ι` the vector `ω` is a standard Gaussian vector of `EuclideanSpace ℝ ι` and
`form α ω` is its inner product with `α`. Hence `form α` is a centered Gaussian of variance
`‖α‖ ^ 2` (`gaussPi_map_form`), and two forms with orthogonal coefficients are jointly Gaussian
and uncorrelated, so independent (`gaussPi_map_form_pair`).

## Main results

* `gaussPi_window_le`: a unit form lands in a window of width `δ` with probability at most
  `δ / √(2π)`, the peak density times the width.
* `gaussPi_tail_le`: Chebyshev's bound `1 / T ^ 2` on the tail of a unit form.
* `gaussPi_between_le_arccos`: **Sheppard's bound.** A threshold separates two unit forms with
  correlation `ρ` with probability at most `arccos ρ / π`. At threshold `0` this is Sheppard's
  formula for the probability that two correlated Gaussians differ in sign.

The proof of Sheppard's bound has four steps.

1. *Change of variables.* For coefficients of equal norm, `U = form (α + β)` and
   `V = form (β - α)` are independent, and a crossing at `t` forces `|U - 2t| ≤ |V|`.
2. *Anderson's inequality on the line* (`gaussianReal_Icc_le`). A centered Gaussian gives the
   interval `[c - w, c + w]` at most the mass of `[-w, w]`. Conditioning on `V` removes the
   shift `2t`.
3. *Planar angle law* (`prod_gaussianReal_abs_le_abs`). Rescaling `U` and `V` to standard Gaussians
   `Z_1`, `Z_2` turns `|U| ≤ |V|` into `|Z_1| ≤ k |Z_2|` with `k = ‖β - α‖ / ‖α + β‖`. In
   polar coordinates this event constrains only the angle, to two arcs of total length
   `4 arctan k`, so it has probability `(2/π) arctan k`.
4. *Half-angle identity* (`two_mul_arctan_tanHalf`). For unit vectors at angle `θ`, with
   `ρ = cos θ`, the ratio `k` is `tanHalf ρ = tan (θ/2)`, and `2 arctan (tan (θ/2)) = θ`.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The standard Gaussian product measure on `ι → ℝ`. -/
noncomputable abbrev gaussPi (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The linear form `ω ↦ ∑ i, α i * ω i` with coefficient vector `α`. -/
noncomputable def form {ι : Type} [Fintype ι] (α : ι → ℝ) (ω : ι → ℝ) : ℝ :=
  ∑ i, α i * ω i

/-- The threshold `t` separates `x` and `y`: it lies strictly above one and weakly below the
other. -/
def Between (t x y : ℝ) : Prop :=
  (x < t ∧ t ≤ y) ∨ (y < t ∧ t ≤ x)

noncomputable instance (t x y : ℝ) : Decidable (Between t x y) := by
  unfold Between; infer_instance

/-- The crossing ratio `√(1 - x) / √(1 + x)`. For unit vectors at angle `θ`, with inner
product `x = cos θ`, it is `tan (θ / 2)`. -/
noncomputable def tanHalf (x : ℝ) : ℝ :=
  Real.sqrt (1 - x) / Real.sqrt (1 + x)

/-! ### Real Gaussians -/

/-- A nondegenerate real Gaussian gives each set at most the peak density `1 / √(2πv)` times
its Lebesgue measure. -/
private theorem gaussianReal_le_mul_volume (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (S : Set ℝ) :
    gaussianReal m v S ≤ ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ * volume S := by
  rw [gaussianReal_apply m hv, ← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- The half-line integral `∫_{x > 0} x exp (-b x ^ 2) = 1 / (2b)`. -/
private theorem integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = (2 * b)⁻¹ := by
  have h := integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) (by simpa using hb)
  have h' : ((∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) : ℝ) : ℂ) = ((2 * b)⁻¹ : ℝ) := by
    rw [← integral_complex_ofReal]
    push_cast
    exact h
  exact_mod_cast h'

/-! ### Laws of Gaussian forms -/

section Forms

variable {ι : Type} [Fintype ι]

/-- A form is the inner product of the coefficient and sample vectors. -/
private theorem form_eq_inner (a ω : ι → ℝ) :
    form a ω = innerSL ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ ι) (WithLp.toLp 2 ω) := by
  simp [form, PiLp.inner_apply, mul_comm]

/-- A Gaussian form is a measurable function of the sample. -/
theorem measurable_form (α : ι → ℝ) : Measurable (form α) := by
  unfold form; fun_prop

/-- Under the standard Gaussian, the inner product with `u` has law `gaussianReal 0 ‖u‖ ^ 2`. -/
private theorem map_innerSL_stdGaussian (u : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (innerSL ℝ u) =
      gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]

/-- Inner products with orthogonal vectors are independent under the standard Gaussian, since
they are jointly Gaussian with covariance `⟪u, v⟫ = 0`. -/
private theorem map_pair_stdGaussian (u v : EuclideanSpace ℝ ι) (huv : inner ℝ u v = 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => (innerSL ℝ u x, innerSL ℝ v x)) =
      (gaussianReal 0 (‖u‖ ^ 2).toNNReal).prod (gaussianReal 0 (‖v‖ ^ 2).toNNReal) := by
  have hlaw : HasGaussianLaw (fun x => (innerSL ℝ u x, innerSL ℝ v x))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))
  have hcov : cov[innerSL ℝ u, innerSL ℝ v; stdGaussian (EuclideanSpace ℝ ι)] = 0 := by
    have h := covarianceBilin_apply_eq_cov (μ := stdGaussian (EuclideanSpace ℝ ι))
      IsGaussian.memLp_two_id u v
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at h
    exact h.symm.trans huv
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1
      (hlaw.indepFun_of_covariance_eq_zero hcov),
    map_innerSL_stdGaussian, map_innerSL_stdGaussian]

/-- **The law of a Gaussian form**: `form a` is a centered Gaussian of variance `‖a‖ ^ 2`. -/
theorem gaussPi_map_form (a : ι → ℝ) :
    (gaussPi ι).map (form a) = gaussianReal 0 (∑ i, a i ^ 2).toNNReal := by
  have h : form a = innerSL ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ ι) ∘ WithLp.toLp 2 := by
    funext ω; exact form_eq_inner a ω
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
    map_innerSL_stdGaussian, EuclideanSpace.real_norm_sq_eq]

/-- **Orthogonal forms are independent**: two Gaussian forms with orthogonal coefficients have
joint law the product of their marginal laws. -/
theorem gaussPi_map_form_pair (a b : ι → ℝ) (hab : ∑ i, a i * b i = 0) :
    (gaussPi ι).map (fun ω => (form a ω, form b ω)) =
      (gaussianReal 0 (∑ i, a i ^ 2).toNNReal).prod
        (gaussianReal 0 (∑ i, b i ^ 2).toNNReal) := by
  have h : (fun ω => (form a ω, form b ω)) =
      (fun x => (innerSL ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ ι) x,
        innerSL ℝ (WithLp.toLp 2 b : EuclideanSpace ℝ ι) x)) ∘ WithLp.toLp 2 := by
    funext ω; simp only [Function.comp_apply, form_eq_inner]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
    map_pair_stdGaussian, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa [PiLp.inner_apply, mul_comm] using hab

/-! ### Windows and tails -/

/-- **Window bound.** A unit Gaussian form lands in a window of width `δ` with probability at
most `δ / √(2π)`. -/
theorem gaussPi_window_le (α : ι → ℝ) (hα : ∑ i, α i ^ 2 = 1)
    (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussPi ι).real {ω | s ≤ form α ω ∧ form α ω < s + δ} ≤ δ / Real.sqrt (2 * Real.pi) := by
  have hset : {ω | s ≤ form α ω ∧ form α ω < s + δ} = form α ⁻¹' Ico s (s + δ) := rfl
  rw [hset, ← map_measureReal_apply (measurable_form α) measurableSet_Ico, gaussPi_map_form, hα,
    Real.toNNReal_one]
  have h := gaussianReal_le_mul_volume 0 one_ne_zero (Ico s (s + δ))
  rw [Real.volume_Ico, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)] at h
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans_eq ?_
  simp [div_eq_inv_mul]

/-- **Tail bound.** By Chebyshev's inequality, a unit Gaussian form has absolute value at least
`T` with probability at most `1 / T ^ 2`. -/
theorem gaussPi_tail_le (α : ι → ℝ) (hα : ∑ i, α i ^ 2 = 1)
    {T : ℝ} (hT : 0 < T) :
    (gaussPi ι).real {ω | T ≤ |form α ω|} ≤ 1 / T ^ 2 := by
  have hset : {ω | T ≤ |form α ω|} = form α ⁻¹' {x | T ≤ |x|} := rfl
  rw [hset, ← map_measureReal_apply (measurable_form α) (measurableSet_le (by fun_prop)
    (by fun_prop)), gaussPi_map_form, hα, Real.toNNReal_one]
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (memLp_id_gaussianReal 2) hT
  simp only [variance_id_gaussianReal] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa using h

end Forms

/-! ### The planar angle law -/

section Angle

open Real

/-- The standard planar Gaussian density in polar coordinates is `exp (-r ^ 2 / 2) / (2π)`. -/
private theorem gaussianPDFReal_mul_polar (r θ : ℝ) :
    gaussianPDFReal 0 1 (r * cos θ) * gaussianPDFReal 0 1 (r * sin θ) =
      (2 * π)⁻¹ * exp (-2⁻¹ * r ^ 2) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 2
  linear_combination (-2⁻¹ * r ^ 2) * sin_sq_add_cos_sq θ

/-- The angles with `|cos θ| ≤ k |sin θ|` are those with `|cos θ| ≤ sin (arctan k)`. -/
private theorem abs_cos_le_mul_abs_sin_iff {k : ℝ} (hk : 0 ≤ k) (θ : ℝ) :
    |cos θ| ≤ k * |sin θ| ↔ |cos θ| ≤ sin (arctan k) := by
  have hs : 0 ≤ sin (arctan k) := sin_arctan_nonneg.2 hk
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), ← sq_le_sq₀ (abs_nonneg _) hs, mul_pow,
    sq_abs, sq_abs, sin_arctan, div_pow, sq_sqrt (by positivity), sin_sq,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The angles in `(-π, π)` with `|cos θ| ≤ k |sin θ|` form two arcs of half-width
`arctan k`, centered at `±π/2`. -/
private theorem angle_set_eq {k : ℝ} (hk : 0 ≤ k) :
    {θ : ℝ | |cos θ| ≤ k * |sin θ|} ∩ Ioo (-π) π =
      Icc (π / 2 - arctan k) (π / 2 + arctan k) ∪
        Icc (-(π / 2 + arctan k)) (-(π / 2 - arctan k)) := by
  set a := arctan k with ha
  have ha0 : 0 ≤ a := arctan_nonneg.2 hk
  have ha1 : a < π / 2 := arctan_lt_pi_div_two k
  have hmem : ∀ ψ ∈ Icc (0 : ℝ) π,
      |cos ψ| ≤ sin a ↔ π / 2 - a ≤ ψ ∧ ψ ≤ π / 2 + a := by
    intro ψ hψ
    have h1 : π / 2 - a ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
    have h2 : π / 2 + a ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
    have e1 : -sin a = cos (π / 2 + a) := by rw [add_comm, cos_add_pi_div_two]
    rw [abs_le, e1, ← cos_pi_div_two_sub, strictAntiOn_cos.le_iff_ge h2 hψ,
      strictAntiOn_cos.le_iff_ge hψ h1, and_comm]
  ext θ
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, mem_Icc]
  rw [abs_cos_le_mul_abs_sin_iff hk, ← ha]
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [← cos_abs] at h
    have := (hmem |θ| ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩).1 h
    rcases abs_cases θ with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at this
    · exact Or.inl this
    · exact Or.inr ⟨by linarith, by linarith⟩
  · intro h
    have hθ : π / 2 - a ≤ |θ| ∧ |θ| ≤ π / 2 + a := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hb := abs_lt.1 (show |θ| < π by linarith)
    refine ⟨?_, by linarith, by linarith⟩
    rw [← cos_abs]
    exact (hmem |θ| ⟨abs_nonneg _, by linarith⟩).2 hθ

/-- The angles in `(-π, π)` with `|cos θ| ≤ k |sin θ|` have total length `4 arctan k`. -/
private theorem volume_angle_set {k : ℝ} (hk : 0 ≤ k) :
    volume ({θ : ℝ | |cos θ| ≤ k * |sin θ|} ∩ Ioo (-π) π) = ENNReal.ofReal (4 * arctan k) := by
  have ha0 : 0 ≤ arctan k := arctan_nonneg.2 hk
  have ha1 : arctan k < π / 2 := arctan_lt_pi_div_two k
  rw [angle_set_eq hk, measure_union _ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1; ring
  · refine Set.disjoint_left.2 fun θ h1 h2 => ?_
    linarith [h1.1, h2.2]

/-- The radial factor `r exp (-r ^ 2 / 2)` of the planar Gaussian integrates to one. -/
private theorem lintegral_radial :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((2 * π)⁻¹ * (r * exp (-2⁻¹ * r ^ 2))) =
      ENNReal.ofReal (2 * π)⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul,
    integral_Ioi_mul_exp_neg_mul_sq (by norm_num)]
  · norm_num
  · exact ((integrable_mul_exp_neg_mul_sq (by norm_num)).const_mul _).integrableOn
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    have : 0 < r := hr
    positivity

/-- The planar angle law for the product of two standard Gaussians. -/
private theorem prod_gaussianReal_abs_le (k : ℝ) (hk : 0 ≤ k) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} =
      ENNReal.ofReal (2 / π * arctan k) := by
  set A : Set (ℝ × ℝ) := {p | |p.1| ≤ k * |p.2|} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  set B : Set ℝ := {θ | |cos θ| ≤ k * |sin θ|} with hB
  have hBm : MeasurableSet B := measurableSet_le (by fun_prop) (by fun_prop)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    withDensity_apply _ hAm, ← Measure.volume_eq_prod, ← lintegral_indicator hAm,
    ← lintegral_comp_polarCoord_symm]
  have hint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • A.indicator
          (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p) =
        ENNReal.ofReal ((2 * π)⁻¹ * (p.1 * exp (-2⁻¹ * p.1 ^ 2))) * B.indicator 1 p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hiff : (r * cos θ, r * sin θ) ∈ A ↔ θ ∈ B := by
      simp only [hA, hB, mem_ofPred_eq, abs_mul, abs_of_pos hr]
      rw [mul_left_comm, mul_le_mul_iff_right₀ hr]
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hθ : θ ∈ B
    · rw [indicator_of_mem (hiff.2 hθ), indicator_of_mem hθ, Pi.one_apply, mul_one,
        gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_mul_polar, ← ENNReal.ofReal_mul hr.le]
      congr 1; ring
    · rw [indicator_of_notMem (mt hiff.1 hθ), indicator_of_notMem hθ, mul_zero, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hint,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r => ENNReal.ofReal ((2 * π)⁻¹ * (r * exp (-2⁻¹ * r ^ 2))))
      (g := B.indicator 1) (by fun_prop) ((measurable_one.indicator hBm).aemeasurable),
    lintegral_radial,
    lintegral_indicator_one hBm, Measure.restrict_apply hBm, volume_angle_set hk,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- `gaussianReal 0 s` is the image of the standard Gaussian under `x ↦ √s x`. -/
private theorem gaussianReal_map_sqrt_mul (s : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => √(s : ℝ) * x) = gaussianReal 0 s := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp

/-- The planar angle law for independent centered Gaussians of variances `s > 0` and `r`. -/
private theorem prod_gaussianReal_abs_le_abs (s r : ℝ≥0) (hs : s ≠ 0) :
    ((gaussianReal 0 s).prod (gaussianReal 0 r)) {p : ℝ × ℝ | |p.1| ≤ |p.2|} =
      ENNReal.ofReal (2 / π * arctan (√(r : ℝ) / √(s : ℝ))) := by
  have hs' : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← gaussianReal_map_sqrt_mul s, ← gaussianReal_map_sqrt_mul r,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  have hpre : Prod.map (fun x => √(s : ℝ) * x) (fun x => √(r : ℝ) * x) ⁻¹'
      {p : ℝ × ℝ | |p.1| ≤ |p.2|} = {p : ℝ × ℝ | |p.1| ≤ √(r : ℝ) / √(s : ℝ) * |p.2|} := by
    ext p
    simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hs', mul_comm]
  rw [hpre, prod_gaussianReal_abs_le _ (by positivity)]

end Angle

/-! ### Anderson's inequality on the line -/

/-- If translating by `2w` does not increase `f` to the right of `-w`, then the interval of
radius `w` around `c ≥ 0` carries at most the mass of the centered one: the two intervals share
`[c - w, w]`, and the translation carries `[-w, c - w]` onto `[w, c + w]`. -/
private theorem intervalIntegral_shift_le {f : ℝ → ℝ} (hf : Continuous f) {c w : ℝ}
    (hc : 0 ≤ c) (hmono : ∀ x, -w ≤ x → f (x + 2 * w) ≤ f x) :
    ∫ x in (c - w)..(c + w), f x ≤ ∫ x in (-w)..w, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (c - w) w) (hf.intervalIntegrable w (c + w))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-w) (c - w)) (hf.intervalIntegrable (c - w) w)
  have h3 : ∫ x in w..(c + w), f x = ∫ x in (-w)..(c - w), f (x + 2 * w) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have h4 : ∫ x in (-w)..(c - w), f (x + 2 * w) ≤ ∫ x in (-w)..(c - w), f x :=
    intervalIntegral.integral_mono_on (by linarith)
      ((hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
      fun x hx => hmono x hx.1
  linarith

/-- The centered Gaussian density decreases under translation by `2w` to the right of `-w`. -/
private theorem gaussianPDFReal_add_two_mul_le (v : ℝ≥0) {w x : ℝ} (hw : 0 ≤ w)
    (hx : -w ≤ x) : gaussianPDFReal 0 v (x + 2 * w) ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal_def, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- **Anderson's inequality on the line.** A centered Gaussian gives an interval of radius `w`
the most mass when it is centered at the mean. -/
theorem gaussianReal_Icc_le (v : ℝ≥0) (c w : ℝ) :
    gaussianReal 0 v (Icc (c - w) (c + w)) ≤ gaussianReal 0 v (Icc (-w) w) := by
  rcases lt_or_ge w 0 with hw | hw
  · rw [Icc_eq_empty (by linarith), measure_empty]
    exact bot_le
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Icc (-w) w from
      ⟨by linarith, hw⟩)]
    exact prob_le_one
  rw [gaussianReal_apply_eq_integral _ hv, gaussianReal_apply_eq_integral _ hv,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcont : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hmono : ∀ x, -w ≤ x → gaussianPDFReal 0 v (x + 2 * w) ≤ gaussianPDFReal 0 v x :=
    fun x hx => gaussianPDFReal_add_two_mul_le v hw hx
  rcases le_total 0 c with hc | hc
  · exact intervalIntegral_shift_le hcont hc hmono
  · -- Reflect through the mean, using that the density is even.
    have hrefl : ∫ x in (c - w)..(c + w), gaussianPDFReal 0 v x =
        ∫ x in (-c - w)..(-c + w), gaussianPDFReal 0 v x := by
      calc ∫ x in (c - w)..(c + w), gaussianPDFReal 0 v x
          = ∫ x in (c - w)..(c + w), gaussianPDFReal 0 v (-x) := by
            simp [gaussianPDFReal_def]
        _ = _ := by
            rw [intervalIntegral.integral_comp_neg]
            congr 1 <;> ring
    rw [hrefl]
    exact intervalIntegral_shift_le hcont (by linarith) hmono

/-- Anderson's inequality for the event `|X - c| ≤ |Y|`, with `X` and `Y` independent and `X`
a centered Gaussian: conditioning on `Y`, the shift `c` only decreases the probability. -/
private theorem prod_gaussianReal_sub_le (s r : ℝ≥0) (c : ℝ) :
    ((gaussianReal 0 s).prod (gaussianReal 0 r)) {p : ℝ × ℝ | |p.1 - c| ≤ |p.2|} ≤
      ((gaussianReal 0 s).prod (gaussianReal 0 r)) {p : ℝ × ℝ | |p.1| ≤ |p.2|} := by
  rw [Measure.prod_apply_symm (measurableSet_le (by fun_prop) (by fun_prop)),
    Measure.prod_apply_symm (measurableSet_le (by fun_prop) (by fun_prop))]
  refine lintegral_mono fun y => ?_
  have e1 : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | |p.1 - c| ≤ |p.2|} =
      Icc (c - |y|) (c + |y|) := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | |p.1| ≤ |p.2|} = Icc (-|y|) |y| := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
    exact abs_le
  rw [e1, e2]
  exact gaussianReal_Icc_le s c |y|

/-! ### Sheppard's bound -/

/-- A threshold separating two values lies within half their gap of their midpoint. -/
private theorem abs_add_sub_two_mul_le_of_between {t x y : ℝ} (h : Between t x y) :
    |x + y - 2 * t| ≤ |y - x| := by
  refine abs_le.2 ⟨?_, ?_⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (y - x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith

/-- **Sheppard's bound for equal norms.** For coefficient vectors of equal norm with nonzero
sum, a threshold separates the two Gaussian forms with probability at most
`(2/π) arctan (‖β - α‖ / ‖α + β‖)`. -/
theorem gaussPi_between_le_arctan {ι : Type} [Fintype ι] (α β : ι → ℝ)
    (hnorm : ∑ i, α i ^ 2 = ∑ i, β i ^ 2) (hsum : 0 < ∑ i, (α i + β i) ^ 2) (t : ℝ) :
    (gaussPi ι).real {ω | Between t (form α ω) (form β ω)} ≤
      2 / Real.pi *
        Real.arctan (Real.sqrt (∑ i, (β i - α i) ^ 2) / Real.sqrt (∑ i, (α i + β i) ^ 2)) := by
  set a : ι → ℝ := fun i => β i - α i with ha
  set b : ι → ℝ := fun i => α i + β i with hb
  have hba : ∑ i, b i * a i = 0 := by
    have h : ∀ i, b i * a i = β i ^ 2 - α i ^ 2 := fun i => by simp only [ha, hb]; ring
    simp_rw [h, Finset.sum_sub_distrib, hnorm, sub_self]
  set S : Set (ℝ × ℝ) := {p | |p.1 - 2 * t| ≤ |p.2|} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have hsub : {ω | Between t (form α ω) (form β ω)} ⊆
      (fun ω => (form b ω, form a ω)) ⁻¹' S := by
    intro ω hω
    have hU : form b ω = form α ω + form β ω := by
      simp only [form, hb, add_mul, Finset.sum_add_distrib]
    have hV : form a ω = form β ω - form α ω := by
      simp only [form, ha, sub_mul, Finset.sum_sub_distrib]
    simpa only [mem_preimage, hS, mem_ofPred_eq, hU, hV] using
      abs_add_sub_two_mul_le_of_between hω
  have hpair : Measurable fun ω => (form b ω, form a ω) :=
    (measurable_form b).prodMk (measurable_form a)
  have hs0 : (∑ i, b i ^ 2).toNNReal ≠ 0 := by simpa [hb] using hsum
  have hnn : ∀ c : ι → ℝ, 0 ≤ ∑ i, c i ^ 2 := fun c => Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (gaussPi ι).real {ω | Between t (form α ω) (form β ω)}
      ≤ (gaussPi ι).real ((fun ω => (form b ω, form a ω)) ⁻¹' S) := measureReal_mono hsub
    _ = ((gaussianReal 0 (∑ i, b i ^ 2).toNNReal).prod
          (gaussianReal 0 (∑ i, a i ^ 2).toNNReal)).real S := by
        rw [← map_measureReal_apply hpair hSm, gaussPi_map_form_pair b a hba]
    _ ≤ ((gaussianReal 0 (∑ i, b i ^ 2).toNNReal).prod
          (gaussianReal 0 (∑ i, a i ^ 2).toNNReal)).real {p : ℝ × ℝ | |p.1| ≤ |p.2|} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (prod_gaussianReal_sub_le _ _ _)
    _ = _ := by
        rw [measureReal_def, prod_gaussianReal_abs_le_abs _ _ hs0,
          ENNReal.toReal_ofReal (by positivity [Real.arctan_nonneg.2 (by positivity :
            0 ≤ √(((∑ i, a i ^ 2).toNNReal : ℝ)) / √(((∑ i, b i ^ 2).toNNReal : ℝ)))]),
          Real.coe_toNNReal _ (hnn a), Real.coe_toNNReal _ (hnn b)]

/-- **Half-angle identity.** `2 arctan (tan (θ/2)) = θ`, in the form
`2 arctan (tanHalf x) = arccos x`. -/
theorem two_mul_arctan_tanHalf {x : ℝ} (hx : -1 < x) (hx1 : x ≤ 1) :
    2 * Real.arctan (tanHalf x) = Real.arccos x := by
  set y := tanHalf x with hy
  have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hy2 : y ^ 2 = (1 - x) / (1 + x) := by
    rw [hy, tanHalf, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hcos : Real.cos (2 * Real.arctan y) = x := by
    have h1 : (0 : ℝ) < 1 + x := by linarith
    rw [Real.cos_two_mul, Real.cos_sq_arctan, hy2]
    field_simp
    ring
  rw [← hcos, Real.arccos_cos (by positivity [Real.arctan_nonneg.2 hy0])
    (by linarith [Real.arctan_lt_pi_div_two y])]

/-- **Sheppard's bound.** A threshold separates two unit Gaussian forms with probability at
most `arccos ρ / π`, where `ρ = ∑ i, α i * β i` is their correlation. -/
theorem gaussPi_between_le_arccos {ι : Type} [Fintype ι] {α β : ι → ℝ}
    (hα : ∑ i, α i ^ 2 = 1) (hβ : ∑ i, β i ^ 2 = 1) (hx : -1 < ∑ i, α i * β i) (t : ℝ) :
    (gaussPi ι).real {ω | Between t (form α ω) (form β ω)} ≤
      Real.arccos (∑ i, α i * β i) / Real.pi := by
  set x := ∑ i, α i * β i with hxdef
  have hplus : ∑ i, (α i + β i) ^ 2 = 2 * (1 + x) := by
    have h : ∀ i, (α i + β i) ^ 2 = α i ^ 2 + β i ^ 2 + 2 * (α i * β i) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hα, hβ, hxdef]
    ring
  have hminus : ∑ i, (β i - α i) ^ 2 = 2 * (1 - x) := by
    have h : ∀ i, (β i - α i) ^ 2 = α i ^ 2 + β i ^ 2 - 2 * (α i * β i) := fun i => by ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hα, hβ,
      hxdef]
    ring
  have hx1 : x ≤ 1 := by
    have : 0 ≤ ∑ i, (β i - α i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  refine (gaussPi_between_le_arctan α β (by rw [hα, hβ]) (by rw [hplus]; linarith) t).trans_eq ?_
  rw [hplus, hminus, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
    mul_div_mul_left _ _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    show √(1 - x) / √(1 + x) = tanHalf x from rfl, ← two_mul_arctan_tanHalf hx hx1]
  ring

end Gaussian

end
/-! ## Layouts/SecondMoment.lean -/
section


/-!
# Second-moment concentration for local events

Let `Y` count the events `A k`, `k ∈ F`, under a product of probability measures, where each
event depends only on the coordinates in a finite set `S k`, and each `S k` meets at most `D` of
the sets `S l`, `l ∈ F`.

* Two events whose coordinate sets are disjoint are functions of disjoint blocks of independent
  coordinates, so their indicators are independent and have covariance zero.
* Any two indicators have covariance at most one.

Summing the covariances over pairs gives `Var Y ≤ |F| D`, and Chebyshev's inequality bounds the
probability that `Y` deviates from its mean `∑ k, P(A k)` by at least `c` by `|F| D / c ^ 2`.
Locality is expressed by Mathlib's `DependsOn`, and the coordinate spaces are arbitrary.

## Main results

* `Proofs.Gaussian.pi_variance_sum_indicator_le`: `Var Y ≤ |F| D`.
* `Proofs.Gaussian.pi_deviation_le`: `P(|Y - E Y| ≥ c) ≤ |F| D / c ^ 2`.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory

/-- The unit indicator of a measurable set is square integrable under a finite measure. -/
private theorem memLp_indicator_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    MemLp (s.indicator fun _ => (1 : ℝ)) 2 ν :=
  memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top ν s))

/-- Two unit indicators have covariance `P(s ∩ t) - P(s) P(t) ≤ 1`. -/
private theorem covariance_indicator_le_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cov[s.indicator fun _ => (1 : ℝ), t.indicator fun _ => (1 : ℝ); ν] ≤ 1 := by
  have hst : (s.indicator fun _ => (1 : ℝ)) * t.indicator (fun _ => (1 : ℝ)) =
      (s ∩ t).indicator fun _ => (1 : ℝ) :=
    Set.inter_indicator_one.symm
  rw [covariance_eq_sub (memLp_indicator_one hs) (memLp_indicator_one ht), hst,
    integral_indicator_const _ (hs.inter ht), integral_indicator_const _ hs,
    integral_indicator_const _ ht]
  simp only [smul_eq_mul, mul_one]
  have h₁ : ν.real (s ∩ t) ≤ 1 := measureReal_le_one
  nlinarith [measureReal_nonneg (μ := ν) (s := s), measureReal_nonneg (μ := ν) (s := t)]

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- The indicator of a measurable event depending only on the coordinates in `S` is a
measurable function of those coordinates: freeze the others at `ω₀`. -/
private theorem exists_indicator_eq_comp {S : Finset ι} {A : Set (Π i, Ω i)}
    (hA : MeasurableSet A) (hdep : DependsOn (· ∈ A) (S : Set ι)) (ω₀ : Π i, Ω i) :
    ∃ g : (Π i : S, Ω i) → ℝ, Measurable g ∧
      A.indicator (fun _ => (1 : ℝ)) = g ∘ fun ω (i : S) => ω i := by
  classical
  refine ⟨fun y => A.indicator (fun _ => (1 : ℝ)) (Function.updateFinset ω₀ S y),
    (measurable_const.indicator hA).comp measurable_updateFinset, ?_⟩
  funext ω
  have hmem : (Function.updateFinset ω₀ S (fun i : S => ω i) ∈ A) = (ω ∈ A) :=
    hdep fun i hi => by simp [Function.updateFinset, Finset.mem_coe.1 hi]
  exact Set.indicator_eq_indicator (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
    (iff_of_eq hmem).symm rfl

/-- Events depending on disjoint sets of coordinates have independent indicators under a
product of probability measures. -/
private theorem indepFun_indicator_of_disjoint {S T : Finset ι} {A B : Set (Π i, Ω i)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdepA : DependsOn (· ∈ A) (S : Set ι))
    (hdepB : DependsOn (· ∈ B) (T : Set ι)) (hST : Disjoint S T) :
    IndepFun (A.indicator fun _ => (1 : ℝ)) (B.indicator fun _ => (1 : ℝ)) (Measure.pi μ) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  obtain ⟨g, hg, hgA⟩ := exists_indicator_eq_comp hA hdepA ω₀
  obtain ⟨h, hh, hhB⟩ := exists_indicator_eq_comp hB hdepB ω₀
  have hind : iIndepFun (fun i (ω : Π i, Ω i) => ω i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => (id : Ω i → Ω i)) fun _ => aemeasurable_id
  rw [hgA, hhB]
  exact (hind.indepFun_finset S T hST fun i => measurable_pi_apply i).comp hg hh

/-- **Variance of a count of local events.** Under a product of probability measures,
if each event depends only on the coordinates in `S k` and each `S k` meets at most `D`
of the coordinate sets, the number of events that occur has variance at most `|F| D`. -/
theorem pi_variance_sum_indicator_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (F : Finset κ) (A : κ → Set (Π i, Ω i))
    (S : κ → Finset ι) (measurable : ∀ k ∈ F, MeasurableSet (A k))
    (depends : ∀ k ∈ F, DependsOn (· ∈ A k) (S k : Set ι))
    {D : ℕ} (overlap : ∀ k ∈ F, (F.filter fun l => ¬ Disjoint (S k) (S l)).card ≤ D) :
    Var[fun ω => ∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω; Measure.pi μ] ≤
      F.card * D := by
  rw [variance_fun_sum' fun k hk => memLp_indicator_one (measurable k hk)]
  calc ∑ k ∈ F, ∑ l ∈ F, cov[(A k).indicator fun _ => (1 : ℝ),
        (A l).indicator fun _ => (1 : ℝ); Measure.pi μ]
      ≤ ∑ k ∈ F, ∑ l ∈ F, if ¬ Disjoint (S k) (S l) then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
        by_cases hkl : Disjoint (S k) (S l)
        · rw [if_neg (not_not.mpr hkl), (indepFun_indicator_of_disjoint (measurable k hk)
            (measurable l hl) (depends k hk) (depends l hl) hkl).covariance_eq_zero
            (memLp_indicator_one (measurable k hk)) (memLp_indicator_one (measurable l hl))]
        · rw [if_pos hkl]
          exact covariance_indicator_le_one (measurable k hk) (measurable l hl)
    _ = ∑ k ∈ F, ((F.filter fun l => ¬ Disjoint (S k) (S l)).card : ℝ) := by
        simp only [Finset.sum_boole]
    _ ≤ ∑ _k ∈ F, (D : ℝ) := Finset.sum_le_sum fun k hk => by exact_mod_cast overlap k hk
    _ = F.card * D := by simp

/-- **Second-moment concentration for local events.** Under a product of probability
measures on arbitrary measurable spaces, the number of events that occur deviates from
its mean by at least `c` with probability at most `|F| D / c ^ 2`, when each event depends
on a finite set of coordinates and each coordinate set meets at most `D` of them. -/
theorem pi_deviation_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (F : Finset κ) (A : κ → Set (Π i, Ω i))
    (S : κ → Finset ι) (measurable : ∀ k ∈ F, MeasurableSet (A k))
    (depends : ∀ k ∈ F, DependsOn (· ∈ A k) (S k : Set ι))
    {D : ℕ} (overlap : ∀ k ∈ F, (F.filter fun l => ¬ Disjoint (S k) (S l)).card ≤ D)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi μ).real {ω | c ≤ |∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω -
        ∑ k ∈ F, (Measure.pi μ).real (A k)|} ≤ F.card * D / c ^ 2 := by
  have hY : MemLp (fun ω => ∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω) 2
      (Measure.pi μ) :=
    memLp_finsetSum F fun k hk => memLp_indicator_one (measurable k hk)
  have hmean : ∫ ω, ∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω ∂Measure.pi μ =
      ∑ k ∈ F, (Measure.pi μ).real (A k) := by
    rw [integral_finsetSum _ fun k hk =>
      (memLp_indicator_one (measurable k hk)).integrable one_le_two]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_indicator_const _ (measurable k hk), smul_eq_mul, mul_one]
  have cheb := meas_ge_le_variance_div_sq hY hc
  rw [hmean] at cheb
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (cheb.trans ?_)
  exact ENNReal.ofReal_le_ofReal
    (by gcongr; exact pi_variance_sum_indicator_le μ F A S measurable depends overlap)

end Gaussian

end
/-! ## Layouts/Star.lean -/
section


/-!
# Angles in a star

Vectors are functions `ι → ℝ` with the dot product `∑ i, y i * x i`, and the angle between two
unit vectors is the `arccos` of their inner product. A *star* is a family of unit vectors `y j`
each having inner product at least `κ` with a common unit vector `x`. The members of a star are
close to each other:

* `le_inner_of_le_inner`: two of them have inner product at least `4κ - 3`, by expanding
  `‖y - 2x + y'‖ ^ 2 ≥ 0`.
* `sum_inner_ordered_pairs_ge`: if there are `n` of them and `κ ≥ 0`, their inner products over
  ordered pairs sum to at least `n ^ 2 κ ^ 2 - n`. Indeed their sum `S` has squared norm `n`
  plus that sum, and `‖S‖ ≥ ⟨S, x⟩ ≥ n κ` by Cauchy-Schwarz.

Angles are then bounded by concavity:

* `sum_arccos_le`: `arccos` is antitone, and concave on `[0, 1]` since its derivative
  `-1 / √(1 - x ^ 2)` is antitone there. By Jensen's inequality, a family of arguments in
  `[0, 1]` with average at least `x₀` has `arccos`-sum at most the family size times `arccos x₀`.
* `sum_arccos_star_le_of_average`: in a star of three with `κ ≥ 3/4`, the six ordered-pair
  inner products lie in `[4κ - 3, 1] ⊆ [0, 1]`; if they sum to at least `6 a`, the six angles sum
  to at most `6 arccos a`.
-/


namespace Gaussian

/-! ### Inner products in a star -/

/-- Cauchy-Schwarz for unit vectors: their inner product is at most one. -/
private theorem inner_le_one {ι : Type} [Fintype ι] {y y' : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) (hy' : ∑ i, y' i ^ 2 = 1) : ∑ i, y i * y' i ≤ 1 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y y'
  nlinarith

/-- Unit vectors close to a common unit vector are close to each other. -/
theorem le_inner_of_le_inner {ι : Type} [Fintype ι] {x y y' : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) (hy' : ∑ i, y' i ^ 2 = 1) {κ : ℝ}
    (hyx : κ ≤ ∑ i, y i * x i) (hy'x : κ ≤ ∑ i, y' i * x i) :
    4 * κ - 3 ≤ ∑ i, y i * y' i := by
  have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i - 2 * x i + y' i)
  have e : ∑ i, (y i - 2 * x i + y' i) ^ 2 = ∑ i, y i ^ 2 + 4 * ∑ i, x i ^ 2 + ∑ i, y' i ^ 2
      - 4 * ∑ i, y i * x i - 4 * ∑ i, y' i * x i + 2 * ∑ i, y i * y' i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The squared norm of a sum of unit vectors is the family size plus the inner products over
ordered pairs. -/
private theorem sum_sq_sum_eq {ι J : Type} [Fintype ι] [DecidableEq J] (s : Finset J)
    (y : J → ι → ℝ) (hy : ∀ j ∈ s, ∑ i, y j i ^ 2 = 1) :
    ∑ i, (∑ j ∈ s, y j i) ^ 2 = s.card + ∑ j ∈ s, ∑ j' ∈ s.erase j, ∑ i, y j i * y j' i := by
  calc ∑ i, (∑ j ∈ s, y j i) ^ 2 = ∑ j ∈ s, ∑ j' ∈ s, ∑ i, y j i * y j' i := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ s, (1 + ∑ j' ∈ s.erase j, ∑ i, y j i * y j' i) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.add_sum_erase _ _ hj, ← hy j hj]
        simp only [sq]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- **Star inequality.** If `n` unit vectors each have inner product at least `κ ≥ 0` with a
unit vector, the sum of their inner products over ordered pairs is at least `n ^ 2 κ ^ 2 - n`. -/
theorem sum_inner_ordered_pairs_ge {ι J : Type} [Fintype ι] [DecidableEq J] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (s : Finset J) (y : J → ι → ℝ)
    (hy : ∀ j ∈ s, ∑ i, y j i ^ 2 = 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hyx : ∀ j ∈ s, κ ≤ ∑ i, y j i * x i) :
    (s.card : ℝ) ^ 2 * κ ^ 2 - s.card ≤
      ∑ j ∈ s, ∑ j' ∈ s.erase j, ∑ i, y j i * y j' i := by
  have hlin : (s.card : ℝ) * κ ≤ ∑ i, (∑ j ∈ s, y j i) * x i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa using Finset.card_nsmul_le_sum s _ κ hyx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ∑ j ∈ s, y j i) x
  rw [hx, mul_one, sum_sq_sum_eq s y hy] at hcs
  have h0 : 0 ≤ (s.card : ℝ) * κ := by positivity
  nlinarith

/-! ### Angles in a star -/

/-- `arccos` is concave on `[0, 1]`. -/
private theorem concaveOn_arccos : ConcaveOn ℝ (Set.Icc 0 1) Real.arccos := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) Real.continuous_arccos.continuousOn
    ?_ ?_ <;> rw [interior_Icc]
  · intro x hx
    exact (Real.differentiableAt_arccos.2
      ⟨(by linarith [hx.1] : (-1 : ℝ) < x).ne', hx.2.ne⟩).differentiableWithinAt
  · intro a ha b hb hab
    rw [Real.deriv_arccos]
    have hb' : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    exact neg_le_neg (one_div_le_one_div_of_le (Real.sqrt_pos.2 hb')
      (Real.sqrt_le_sqrt (by nlinarith [ha.1])))

/-- **Concavity bound for `arccos`.** `arccos` is concave on `[0, 1]` and antitone, so a finite
family of arguments in that interval with average at least `x₀` has `arccos`-sum at most the
family size times `arccos x₀`. -/
theorem sum_arccos_le {J : Type} (s : Finset J) (x : J → ℝ) {x₀ : ℝ}
    (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1) (hsum : s.card * x₀ ≤ ∑ j ∈ s, x j) :
    ∑ j ∈ s, Real.arccos (x j) ≤ s.card * Real.arccos x₀ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have h := concaveOn_arccos.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := x)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have hmono : Real.arccos ((s.card : ℝ)⁻¹ * ∑ j ∈ s, x j) ≤ Real.arccos x₀ :=
    Real.arccos_le_arccos ((le_inv_mul_iff₀ hn).2 hsum)
  exact (inv_mul_le_iff₀ hn).1 (h.trans hmono)

/-- **Angles in a star of three.** Let three unit vectors each have inner product at least
`κ ≥ 3/4` with a unit vector. If their six ordered-pair inner products sum to at least `6 a`,
then their six ordered-pair angles sum to at most `6 arccos a`. -/
theorem sum_arccos_star_le_of_average {ι J : Type} [Fintype ι] [DecidableEq J] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (s : Finset J) (hs : s.card = 3) (y : J → ι → ℝ)
    (hy : ∀ j ∈ s, ∑ i, y j i ^ 2 = 1) {κ : ℝ} (hκ : 3 / 4 ≤ κ)
    (hyx : ∀ j ∈ s, κ ≤ ∑ i, y j i * x i) {a : ℝ}
    (haverage : 6 * a ≤ ∑ j ∈ s, ∑ j' ∈ s.erase j, ∑ i, y j i * y j' i) :
    ∑ j ∈ s, ∑ j' ∈ s.erase j, Real.arccos (∑ i, y j i * y j' i) ≤
      6 * Real.arccos a := by
  -- The ordered pairs of distinct members of `s`.
  set P := s.sigma fun j => s.erase j
  have hP : (P.card : ℝ) = 6 := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun j hj => Finset.card_erase_of_mem hj, hs]
    simp [hs]
  have hpair : ∀ p ∈ P, 0 ≤ ∑ i, y p.1 i * y p.2 i ∧ ∑ i, y p.1 i * y p.2 i ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
    have h2' := Finset.mem_of_mem_erase h2
    refine ⟨?_, inner_le_one (hy _ h1) (hy _ h2')⟩
    have := le_inner_of_le_inner hx (hy _ h1) (hy _ h2') (hyx _ h1) (hyx _ h2')
    linarith
  have h := sum_arccos_le P (fun p => ∑ i, y p.1 i * y p.2 i) (x₀ := a)
    hpair (by simpa only [hP, P, Finset.sum_sigma] using haverage)
  rwa [hP, Finset.sum_sigma] at h

end Gaussian

end
/-! ## Layouts/Gaussian/Basic.lean -/
section


/-!
# Shared Gaussian layout estimates

Estimates shared by the vertex-score and edge-score layouts: the supports of the scores and how
many of them overlap, deviations of counts of events, and the limiting adjacent correlation of
the kernel rows.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Finset

/-! ### Locality -/

section Locality

variable {W : Type} [Fintype W] (H : SimpleGraph W)

/-- A form depends only on the coordinates where its coefficients are nonzero. -/
theorem form_congr {ι : Type} [Fintype ι] {α : ι → ℝ} {S : Finset ι}
    (hα : ∀ i ∉ S, α i = 0) {ω ω' : ι → ℝ} (h : ∀ i ∈ S, ω i = ω' i) :
    form α ω = form α ω' := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [h i hi]
  · simp [hα i hi]

/-- The coordinates on which the score of an edge depends: the kernel balls of its endpoints. -/
noncomputable def edgeSupport (R : ℕ) : Sym2 W → Finset W :=
  Sym2.lift ⟨fun u v => ball H u R ∪ ball H v R, fun _ _ => union_comm _ _⟩

@[simp] theorem edgeSupport_mk (R : ℕ) (u v : W) :
    edgeSupport H R s(u, v) = ball H u R ∪ ball H v R := rfl

variable {H}

variable [DecidableRel H.Adj]

/-- The number of kernel supports of radius `R` that may meet a given one, in maximum degree
`d`: one bound serves vertex events and edge events alike. -/
def vertexOverlap (d R : ℕ) : ℕ := d ^ (2 * R + 3)

variable (H) in
/-- Boundedly many balls of radius `R` meet a given one. -/
theorem ball_overlap_le {d : ℕ} (hd : 2 ≤ d) (degree : ∀ v, H.degree v ≤ d) (R : ℕ) (v : W) :
    #{w | ¬ Disjoint (ball H v R) (ball H w R)} ≤ vertexOverlap d R := by
  calc _ ≤ #(ball H v (R + R)) :=
        card_le_card fun w hw => mem_ball_of_not_disjoint H (mem_filter.mp hw).2
    _ ≤ d ^ (R + R + 1) := card_ball_le_degree H hd degree v (R + R)
    _ ≤ vertexOverlap d R := Nat.pow_le_pow_right (by lia) (by lia)

end Locality

/-! ### Threshold events -/

section Events

theorem measurableSet_between {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    MeasurableSet {ω | Between t (f ω) (g ω)} := by
  unfold Between
  exact ((measurableSet_lt hf measurable_const).inter (measurableSet_le measurable_const hg)).union
    ((measurableSet_lt hg measurable_const).inter (measurableSet_le measurable_const hf))

end Events

/-! ### Deviations of counts -/

section Deviations

variable {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The event that a count of events deviates from its mean by at least `c`. -/
def deviation {κ : Type} (F : Finset κ) (A : κ → Set (W → ℝ)) (c : ℝ) : Set (W → ℝ) :=
  {ω | c ≤ |∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω - ∑ k ∈ F, (gaussPi W).real (A k)|}

theorem lt_of_notMem_deviation {κ : Type} {F : Finset κ} {A : κ → Set (W → ℝ)} {c : ℝ}
    {ω : W → ℝ} (h : ω ∉ deviation F A c) :
    ∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω < ∑ k ∈ F, (gaussPi W).real (A k) + c := by
  simp only [deviation, Set.mem_ofPred_eq, not_le] at h
  linarith [le_abs_self (∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω -
    ∑ k ∈ F, (gaussPi W).real (A k))]

/-- A count of the elements with a property implying an event is at most the number of
events that occur. -/
theorem card_filter_le_sum_indicator {Ω κ : Type} (F : Finset κ) (A : κ → Set Ω) (ω : Ω)
    (p : κ → Prop) [DecidablePred p] (hp : ∀ k ∈ F, p k → ω ∈ A k) :
    (#(F.filter p) : ℝ) ≤ ∑ k ∈ F, (A k).indicator (fun _ => (1 : ℝ)) ω := by
  rw [card_filter]
  push_cast
  refine sum_le_sum fun k hk => ?_
  split_ifs with h
  · rw [Set.indicator_of_mem (hp k hk h)]
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- At a sample avoiding the deviation event, a count of the elements with a property implying
an event is below the sum of the means plus `c`. -/
theorem card_filter_lt_of_notMem_deviation {κ : Type} {F : Finset κ} {A : κ → Set (W → ℝ)}
    {c : ℝ} {ω : W → ℝ} (h : ω ∉ deviation F A c) (p : κ → Prop) [DecidablePred p]
    (hp : ∀ k ∈ F, p k → ω ∈ A k) :
    (#(F.filter p) : ℝ) < ∑ k ∈ F, (gaussPi W).real (A k) + c :=
  (card_filter_le_sum_indicator F A ω p hp).trans_lt (lt_of_notMem_deviation h)

/-- A set of probability less than one misses some sample. -/
theorem exists_notMem_of_measureReal_lt_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {bad : Set Ω} (h : P.real bad < 1) : ∃ ω, ω ∉ bad := by
  by_contra! hall
  rw [Set.eq_univ_of_forall hall, probReal_univ] at h
  exact lt_irrefl _ h

end Deviations

/-! ### Parameters -/

theorem continuous_correlation : Continuous fun q : ℝ => 2 * q / (1 + q ^ 2) :=
  (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
    fun q => by positivity

/-- The limiting adjacent correlation of the kernel rows in maximum degree `d`,
`2 √(d - 1) / d`: the neighbour correlation of Gaussian waves on the `d`-regular tree. -/
noncomputable def vertexCorrelation (d : ℕ) : ℝ := 2 * Real.sqrt (d - 1) / d

/-- The radial kernel reaches every correlation strictly below its limiting value. -/
theorem exists_decay_radius_degree {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ}
    (hρ : ρ < vertexCorrelation d) :
    ∃ (q : ℝ) (R : ℕ), 0 ≤ q ∧
      ρ ≤ 2 * q / (1 + q ^ 2) - d * ((d - 1 : ℕ) * q ^ 2) ^ R := by
  set D : ℝ := (d : ℝ)
  have hD : 2 ≤ D := by dsimp [D]; exact_mod_cast hd
  set g := vertexCorrelation d
  set q₀ := Real.sqrt (D - 1) / (D - 1)
  have hu : 0 < D - 1 := by linarith
  have hq₀ : 0 < q₀ := by dsimp [q₀]; positivity
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt hu.le
  have hsq : q₀ ^ 2 = 1 / (D - 1) := by dsimp [q₀]; rw [div_pow, hs]; field_simp
  have hlim : 2 * q₀ / (1 + q₀ ^ 2) = g := by
    rw [hsq]
    dsimp [q₀, g, vertexCorrelation]
    change 2 * (Real.sqrt (D - 1) / (D - 1)) / (1 + 1 / (D - 1)) =
      2 * Real.sqrt (D - 1) / D
    field_simp; ring
  obtain ⟨δ, hδ, hκ⟩ := Metric.continuousAt_iff.mp continuous_correlation.continuousAt
    ((g - ρ) / 2) (by linarith)
  set q := q₀ - min δ q₀ / 2
  have hmin : 0 < min δ q₀ := lt_min hδ hq₀
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [min_le_right δ q₀]
  have hqq : q < q₀ := by dsimp [q]; linarith
  have hκq : g - (g - ρ) / 2 < 2 * q / (1 + q ^ 2) := by
    have hdist : dist q q₀ < δ := by
      rw [Real.dist_eq, show q - q₀ = -(min δ q₀ / 2) by dsimp [q]; ring,
        abs_neg, abs_of_pos (by positivity)]
      linarith [min_le_left δ q₀]
    have H := hκ hdist
    rw [Real.dist_eq, hlim] at H
    linarith [neg_abs_le (2 * q / (1 + q ^ 2) - g)]
  have hdecay : (d - 1 : ℕ) * q ^ 2 < (1 : ℝ) := by
    have hq2 : q ^ 2 < q₀ ^ 2 := by gcongr
    have hq2' := mul_lt_mul_of_pos_left hq2 hu
    rw [hsq, mul_one_div_cancel hu.ne'] at hq2'
    simpa only [Nat.cast_sub (by lia : 1 ≤ d), Nat.cast_one, D] using hq2'
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < (g - ρ) / (2 * D)) hdecay
  have hR' := mul_lt_mul_of_pos_left hR (by linarith : 0 < D)
  have hcancel : D * ((g - ρ) / (2 * D)) = (g - ρ) / 2 := by field_simp
  rw [hcancel] at hR'
  exact ⟨q, R, hq0, by linarith⟩

end Gaussian

end
/-! ## Layouts/Gaussian/EdgeScores.lean -/
section


/-!
# Gaussian edge scores and their locality

Normalize the sum of the kernel rows at an edge. Its score depends only on the balls around
its endpoints, so the number of overlapping score supports is bounded by the degree and radius.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Finset

/-! ### Edge vectors and scores -/

section Vectors

variable {W : Type} [Fintype W] (H : SimpleGraph W)

/-- The squared norm of the sum of two unit kernel rows. -/
noncomputable def pairNormSq (q : ℝ) (R : ℕ) (u v : W) : ℝ :=
  ∑ z, (unitKernel H q R u z + unitKernel H q R v z) ^ 2

theorem pairNormSq_comm (q : ℝ) (R : ℕ) (u v : W) :
    pairNormSq H q R u v = pairNormSq H q R v u := by
  simp only [pairNormSq, add_comm]

theorem pairNormSq_eq (q : ℝ) (R : ℕ) (u v : W) :
    pairNormSq H q R u v = 2 + 2 * ∑ z, unitKernel H q R u z * unitKernel H q R v z := by
  have hu := sum_unitKernel_sq H q R u
  have hv := sum_unitKernel_sq H q R v
  have : ∀ z, (unitKernel H q R u z + unitKernel H q R v z) ^ 2 =
      unitKernel H q R u z ^ 2 + unitKernel H q R v z ^ 2 +
        2 * (unitKernel H q R u z * unitKernel H q R v z) := fun z => by ring
  simp only [pairNormSq, this, sum_add_distrib, ← mul_sum, hu, hv]
  ring

/-- The unit vector of an edge: the normalized sum of the kernel rows of its endpoints. -/
noncomputable def edgeVector (q : ℝ) (R : ℕ) : Sym2 W → W → ℝ :=
  Sym2.lift ⟨fun u v z => (unitKernel H q R u z + unitKernel H q R v z) /
      Real.sqrt (pairNormSq H q R u v), fun u v => by
    funext z
    dsimp only
    rw [add_comm, pairNormSq_comm]⟩

@[simp] theorem edgeVector_mk (q : ℝ) (R : ℕ) (u v z : W) :
    edgeVector H q R s(u, v) z = (unitKernel H q R u z + unitKernel H q R v z) /
      Real.sqrt (pairNormSq H q R u v) := rfl

/-- The Gaussian score of an edge at the sample `ω`. -/
noncomputable def edgeScore (q : ℝ) (R : ℕ) (ω : W → ℝ) (e : Sym2 W) : ℝ :=
  form (edgeVector H q R e) ω

theorem measurable_edgeScore (q : ℝ) (R : ℕ) (e : Sym2 W) :
    Measurable fun ω => edgeScore H q R ω e :=
  measurable_form _

variable {H}

theorem sum_edgeVector_sq {q : ℝ} {R : ℕ} {u v : W} (hpos : 0 < pairNormSq H q R u v) :
    ∑ z, edgeVector H q R s(u, v) z ^ 2 = 1 := by
  simp only [edgeVector_mk, div_pow, ← sum_div]
  rw [Real.sq_sqrt hpos.le]
  exact div_self hpos.ne'

/-- The inner product of an edge vector with the row of an endpoint is `√((1 + ρ)/2)`, where
`ρ` is the correlation of the two endpoint rows. -/
theorem sum_edgeVector_mul {q : ℝ} {R : ℕ} {u v : W} (hpos : 0 < pairNormSq H q R u v) :
    ∑ z, edgeVector H q R s(u, v) z * unitKernel H q R v z =
      Real.sqrt ((1 + ∑ z, unitKernel H q R u z * unitKernel H q R v z) / 2) := by
  set ρ := ∑ z, unitKernel H q R u z * unitKernel H q R v z
  have hsq : pairNormSq H q R u v = 2 * (1 + ρ) := by rw [pairNormSq_eq]; ring
  have hpos' : 0 < 1 + ρ := by linarith
  have hnum : ∑ z, (unitKernel H q R u z + unitKernel H q R v z) * unitKernel H q R v z =
      1 + ρ := by
    have hv := sum_unitKernel_sq H q R v
    simp only [add_mul, sum_add_distrib, ← pow_two, hv]
    ring
  simp only [edgeVector_mk, div_mul_eq_mul_div, ← sum_div, hnum, hsq]
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt ((1 + ρ) / 2) =
      Real.sqrt (1 + ρ) / Real.sqrt 2 from Real.sqrt_div' _ (by norm_num)]
  have h1 : 0 < Real.sqrt (1 + ρ) := Real.sqrt_pos.mpr hpos'
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  rw [Real.sq_sqrt hpos'.le]

end Vectors

/-! ### Locality -/

section Locality

variable {W : Type} [Fintype W] (H : SimpleGraph W)

variable {H}

theorem edgeScore_congr {q : ℝ} {R : ℕ} {e : Sym2 W} {S : Finset W}
    (hS : edgeSupport H R e ⊆ S) {ω ω' : W → ℝ} (h : ∀ i ∈ S, ω i = ω' i) :
    edgeScore H q R ω e = edgeScore H q R ω' e := by
  refine form_congr (S := S) (fun z hz => ?_) h
  induction e using Sym2.ind with
  | _ u v =>
    have hz' : z ∉ edgeSupport H R s(u, v) := fun h => hz (hS h)
    rw [edgeSupport_mk, mem_union, not_or] at hz'
    rw [edgeVector_mk, unitKernel_eq_zero_of_notMem_ball H hz'.1,
      unitKernel_eq_zero_of_notMem_ball H hz'.2, add_zero, zero_div]

variable [DecidableRel H.Adj]

/-- The supports of the edges at `v` lie in the ball of radius `R + 1` around `v`. -/
theorem edgeSupport_subset_ball {R : ℕ} {v : W} {e : Sym2 W} (he : e ∈ H.incidenceFinset v) :
    edgeSupport H R e ⊆ ball H v (R + 1) := by
  rw [mem_incidenceFinset] at he
  obtain ⟨hedge, hv⟩ := he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
  rw [edgeSupport_mk]
  exact union_subset (ball_mono H v (Nat.le_succ R))
    (ball_subset_ball_of_adj H ((SimpleGraph.mem_edgeSet H).mp hedge) R)

/-- At most `d |S|` edges have an endpoint in `S`. -/
theorem card_incidence_biUnion_le {d : ℕ} (degree : ∀ v, H.degree v ≤ d) (S : Finset W) :
    #(S.biUnion fun v => H.incidenceFinset v) ≤ d * #S := by
  calc _ ≤ ∑ v ∈ S, #(H.incidenceFinset v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S, d := sum_le_sum fun v _ => by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]; exact degree v
    _ = d * #S := by simp [Nat.mul_comm]

variable (H) in
/-- Boundedly many edge supports meet that of a given edge. -/
theorem edge_overlap_le {d : ℕ} (hd : 2 ≤ d) (degree : ∀ v, H.degree v ≤ d) (R : ℕ)
    {e : Sym2 W} (he : e ∈ H.edgeFinset) :
    #{l ∈ H.edgeFinset | ¬ Disjoint (edgeSupport H R e) (edgeSupport H R l)} ≤
      vertexOverlap d R := by
  induction e using Sym2.ind with
  | _ u v =>
  have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
  have hsupp : edgeSupport H R s(u, v) ⊆ ball H u (R + 1) := by
    rw [edgeSupport_mk]
    exact union_subset (ball_mono H u (Nat.le_succ R)) (ball_subset_ball_of_adj H huv R)
  have hsub : {l ∈ H.edgeFinset | ¬ Disjoint (edgeSupport H R s(u, v)) (edgeSupport H R l)} ⊆
      (ball H u (2 * R + 1)).biUnion (fun c => H.incidenceFinset c) := by
    intro l hl
    obtain ⟨hlE, hdisj⟩ := mem_filter.mp hl
    induction l using Sym2.ind with
    | _ a b =>
    have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hlE
    obtain ⟨z, hz₁, hz₂⟩ := not_disjoint_iff.mp hdisj
    have near (c : W) (hc : z ∈ ball H c R) : c ∈ ball H u (2 * R + 1) := by
      have := mem_ball_of_not_disjoint H
        (not_disjoint_iff.mpr ⟨z, hsupp hz₁, hc⟩)
      rwa [show R + 1 + R = 2 * R + 1 by ring] at this
    rw [edgeSupport_mk, mem_union] at hz₂
    rcases hz₂ with hza | hzb
    · exact mem_biUnion.mpr ⟨a, near a hza, mem_incidenceFinset.mpr
        ⟨(SimpleGraph.mem_edgeSet H).mpr hab, by simp⟩⟩
    · exact mem_biUnion.mpr ⟨b, near b hzb, mem_incidenceFinset.mpr
        ⟨(SimpleGraph.mem_edgeSet H).mpr hab, by simp⟩⟩
  calc _ ≤ #((ball H u (2 * R + 1)).biUnion fun c => H.incidenceFinset c) := card_le_card hsub
    _ ≤ d * #(ball H u (2 * R + 1)) := card_incidence_biUnion_le degree _
    _ ≤ d * d ^ (2 * R + 1 + 1) := Nat.mul_le_mul_left d
        (card_ball_le_degree H hd degree u _)
    _ = vertexOverlap d R := by unfold vertexOverlap; rw [← pow_succ']

end Locality

end Gaussian

end
/-! ## Layouts/Gaussian/Straddle.lean -/
section


/-!
# The straddling probability of one vertex

The three edge vectors at a cubic vertex form a star. Sheppard's bound and the star inequality
bound the probability that their scores fall on both sides of a fixed threshold.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Finset

/-! ### The straddling probability of one vertex -/

section Straddle

variable {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The straddling probability bound `(3/(2π)) arccos ((1 + 3ρ₀)/4)`, for adjacent kernel rows
with correlation at least `ρ₀`. -/
noncomputable def straddleBound (ρ₀ : ℝ) : ℝ :=
  3 / (2 * Real.pi) * Real.arccos ((1 + 3 * ρ₀) / 4)

/-- The event that the edge scores at `v` straddle the threshold `t`. -/
def straddleEvent (q : ℝ) (R : ℕ) (t : ℝ) (v : W) : Set (W → ℝ) :=
  {ω | EdgeStraddles H (edgeScore H q R ω) t v}

variable {H}

/-- The edge vectors at `v` are unit vectors with correlation at least `√((1 + ρ₀)/2)` with the
row of `v`. -/
theorem edgeVector_star (degree : ∀ v, H.degree v ≤ 3) {q : ℝ} (hq0 : 0 ≤ q) {R : ℕ}
    {ρ₀ : ℝ} (hρ₀ : -1 < ρ₀) (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (v : W) {e : Sym2 W} (he : e ∈ H.incidenceFinset v) :
    ∑ z, edgeVector H q R e z ^ 2 = 1 ∧
      Real.sqrt ((1 + ρ₀) / 2) ≤ ∑ z, edgeVector H q R e z * unitKernel H q R v z := by
  rw [mem_incidenceFinset] at he
  obtain ⟨hedge, hv⟩ := he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
  have hadj : H.Adj u v := (SimpleGraph.mem_edgeSet H).mp hedge |>.symm
  have hcorr := hρ.trans (sum_unitKernel_mul_ge H degree hq0 R hadj)
  have hpos : 0 < pairNormSq H q R u v := by rw [pairNormSq_eq]; linarith
  rw [Sym2.eq_swap]
  refine ⟨sum_edgeVector_sq hpos, ?_⟩
  rw [sum_edgeVector_mul hpos]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Three reals on both sides of a threshold give four separated ordered pairs. -/
theorem four_le_between_pairs {t p q r : ℝ} (hlt : p < t ∨ q < t ∨ r < t)
    (hge : t ≤ p ∨ t ≤ q ∨ t ≤ r) :
    (4 : ℝ) ≤ ((if Between t p q then 1 else 0) + (if Between t p r then 1 else 0)) +
      (((if Between t q p then 1 else 0) + (if Between t q r then 1 else 0)) +
        ((if Between t r p then 1 else 0) + (if Between t r q then 1 else 0))) := by
  grind [Between]

/-- A straddling vertex of a cubic graph has at least four separated ordered pairs of edges. -/
theorem indicator_edgeStraddles_le (regular : H.IsRegularOfDegree 3)
    (score : Sym2 W → ℝ) (t : ℝ) (v : W) :
    (if EdgeStraddles H score t v then (1 : ℝ) else 0) ≤
      1 / 4 * ∑ e ∈ H.incidenceFinset v, ∑ e' ∈ (H.incidenceFinset v).erase e,
        if Between t (score e) (score e') then (1 : ℝ) else 0 := by
  split_ifs with h
  swap
  · refine mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
    split_ifs <;> norm_num
  obtain ⟨e₁, he₁, h₁, e₂, he₂, h₂⟩ := h
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ :=
    card_eq_three.mp (card_incidenceFinset_of_regular regular v)
  rw [hs] at he₁ he₂ ⊢
  have hlt : score x < t ∨ score y < t ∨ score z < t := by
    simp only [mem_insert, mem_singleton] at he₁
    rcases he₁ with rfl | rfl | rfl <;> simp [h₁]
  have hge : t ≤ score x ∨ t ≤ score y ∨ t ≤ score z := by
    simp only [mem_insert, mem_singleton] at he₂
    rcases he₂ with rfl | rfl | rfl <;> simp [h₂]
  have ex : ({x, y, z} : Finset (Sym2 W)).erase x = {y, z} := by
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have ey : ({x, y, z} : Finset (Sym2 W)).erase y = {x, z} := by
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have ez : ({x, y, z} : Finset (Sym2 W)).erase z = {x, y} := by
    ext; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton, ex, ey, ez,
    sum_pair hyz, sum_pair hxz, sum_pair hxy]
  have := four_le_between_pairs hlt hge
  linarith

theorem measurableSet_straddleEvent (q : ℝ) (R : ℕ) (t : ℝ) (v : W) :
    MeasurableSet (straddleEvent H q R t v) := by
  have : straddleEvent H q R t v = ⋃ e ∈ H.incidenceFinset v,
      ({ω | edgeScore H q R ω e < t} ∩
        ⋃ e' ∈ H.incidenceFinset v, {ω | t ≤ edgeScore H q R ω e'}) := by
    ext ω
    simp only [straddleEvent, EdgeStraddles, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, exists_prop]
  rw [this]
  refine measurableSet_biUnion _ fun e _ => ?_
  exact (measurableSet_lt (measurable_edgeScore H q R e) measurable_const).inter
    (measurableSet_biUnion _ fun e' _ =>
      measurableSet_le measurable_const (measurable_edgeScore H q R e'))

/-- Whether `v` straddles a threshold depends only on the ball of radius `R + 1` around `v`. -/
theorem dependsOn_straddleEvent (q : ℝ) (R : ℕ) (t : ℝ) (v : W) :
    DependsOn (· ∈ straddleEvent H q R t v) (ball H v (R + 1) : Set W) := by
  classical
  intro ω ω' h
  have hscore : ∀ e ∈ H.incidenceFinset v, edgeScore H q R ω e = edgeScore H q R ω' e :=
    fun e he => edgeScore_congr (edgeSupport_subset_ball he) fun i hi => h i hi
  simp only [straddleEvent, Set.mem_ofPred_eq, EdgeStraddles]
  apply propext
  constructor
  · rintro ⟨e, he, h1, e', he', h2⟩
    exact ⟨e, he, hscore e he ▸ h1, e', he', hscore e' he' ▸ h2⟩
  · rintro ⟨e, he, h1, e', he', h2⟩
    exact ⟨e, he, (hscore e he).symm ▸ h1, e', he', (hscore e' he').symm ▸ h2⟩

/-- In a 3-regular graph, assume `q ≥ 0`, `ρ₀ ≥ 1/8`, and that the explicit truncated-kernel
correlation bound is at least `ρ₀`. If the inner products of the edge vectors at `v` over
ordered pairs sum to at least `6 a`, then `v` straddles any fixed threshold with probability
at most `(3/(2π)) arccos a`. -/
theorem measureReal_straddleEvent_le_of_average (regular : H.IsRegularOfDegree 3)
    {q : ℝ} (hq0 : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 1 / 8 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (t : ℝ) (v : W)
    {a : ℝ} (haverage : 6 * a ≤ ∑ e ∈ H.incidenceFinset v,
      ∑ e' ∈ (H.incidenceFinset v).erase e,
        ∑ z, edgeVector H q R e z * edgeVector H q R e' z) :
    (gaussPi W).real (straddleEvent H q R t v) ≤ 3 / (2 * Real.pi) * Real.arccos a := by
  have degree : ∀ v, H.degree v ≤ 3 := fun v => (regular.degree_eq v).le
  set κ := Real.sqrt ((1 + ρ₀) / 2) with hκ
  have hκ34 : 3 / 4 ≤ κ := by
    rw [hκ, show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have star := fun e (he : e ∈ H.incidenceFinset v) =>
    edgeVector_star degree hq0 (by linarith) hρ v he
  set s := H.incidenceFinset v
  have hs : #s = 3 := card_incidenceFinset_of_regular regular v
  have hxv := sum_unitKernel_sq H q R v
  -- Pairwise correlations are large.
  have pair : ∀ e ∈ s, ∀ e' ∈ s, -1 < ∑ z, edgeVector H q R e z * edgeVector H q R e' z := by
    intro e he e' he'
    have := le_inner_of_le_inner hxv (star e he).1 (star e' he').1 (star e he).2 (star e' he').2
    linarith
  -- The pointwise counting inequality, integrated.
  have hint : ∀ e e', Integrable ({ω : W → ℝ |
      Between t (edgeScore H q R ω e) (edgeScore H q R ω e')}.indicator 1) (gaussPi W) :=
    fun e e' => (integrable_const (1 : ℝ)).indicator
      (measurableSet_between (measurable_edgeScore H q R e) (measurable_edgeScore H q R e') t)
  have count : (gaussPi W).real (straddleEvent H q R t v) ≤
      1 / 4 * ∑ e ∈ s, ∑ e' ∈ s.erase e,
        (gaussPi W).real {ω | Between t (edgeScore H q R ω e) (edgeScore H q R ω e')} := by
    rw [← integral_indicator_one (measurableSet_straddleEvent q R t v)]
    have hpt : ∀ ω, (straddleEvent H q R t v).indicator (1 : (W → ℝ) → ℝ) ω ≤
        1 / 4 * ∑ e ∈ s, ∑ e' ∈ s.erase e,
          {ω : W → ℝ | Between t (edgeScore H q R ω e) (edgeScore H q R ω e')}.indicator 1 ω := by
      intro ω
      have := indicator_edgeStraddles_le regular (edgeScore H q R ω) t v
      simp only [Set.indicator_apply, straddleEvent, Set.mem_ofPred_eq, Pi.one_apply]
      convert this using 1
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg
      (fun _ _ => zero_le_one) ω) ?_ (Filter.Eventually.of_forall hpt)).trans_eq ?_
    · exact Integrable.const_mul (integrable_finsetSum _ fun e _ =>
        integrable_finsetSum _ fun e' _ => hint e e') _
    · rw [integral_const_mul, integral_finsetSum _ fun e _ =>
        integrable_finsetSum _ fun e' _ => hint e e']
      congr 1
      refine sum_congr rfl fun e _ => ?_
      rw [integral_finsetSum _ fun e' _ => hint e e']
      exact sum_congr rfl fun e' _ => integral_indicator_one (measurableSet_between
        (measurable_edgeScore H q R e) (measurable_edgeScore H q R e') t)
  refine count.trans ?_
  -- Sheppard's bound for each separated pair, then the star inequality.
  have hsum := sum_arccos_star_le_of_average hxv s hs (fun e => edgeVector H q R e)
    (fun e he => (star e he).1) hκ34 (fun e he => (star e he).2) haverage
  calc 1 / 4 * ∑ e ∈ s, ∑ e' ∈ s.erase e,
        (gaussPi W).real {ω | Between t (edgeScore H q R ω e) (edgeScore H q R ω e')}
      ≤ 1 / 4 * ∑ e ∈ s, ∑ e' ∈ s.erase e,
          Real.arccos (∑ z, edgeVector H q R e z * edgeVector H q R e' z) / Real.pi := by
        gcongr with e he e' he'
        exact gaussPi_between_le_arccos (star e he).1 (star e' (mem_of_mem_erase he')).1
          (pair e he e' (mem_of_mem_erase he')) t
    _ = 1 / 4 / Real.pi * ∑ e ∈ s, ∑ e' ∈ s.erase e,
          Real.arccos (∑ z, edgeVector H q R e z * edgeVector H q R e' z) := by
        simp only [div_eq_mul_inv, ← sum_mul]; ring
    _ ≤ 1 / 4 / Real.pi * (6 * Real.arccos a) := by gcongr
    _ = 3 / (2 * Real.pi) * Real.arccos a := by ring

/-- **Straddling probability.** If adjacent kernel rows have correlation at least `ρ₀ ≥ 1/8`,
a vertex straddles any fixed threshold with probability at most `straddleBound ρ₀`. -/
theorem measureReal_straddleEvent_le (regular : H.IsRegularOfDegree 3) {q : ℝ} (hq0 : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 1 / 8 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (t : ℝ) (v : W) :
    (gaussPi W).real (straddleEvent H q R t v) ≤ straddleBound ρ₀ := by
  classical
  have degree : ∀ v, H.degree v ≤ 3 := fun v => (regular.degree_eq v).le
  have star := fun e (he : e ∈ H.incidenceFinset v) =>
    edgeVector_star degree hq0 (by linarith) hρ v he
  apply measureReal_straddleEvent_le_of_average regular hq0 hρ₀ hρ
  have hsum := sum_inner_ordered_pairs_ge (sum_unitKernel_sq H q R v)
    (H.incidenceFinset v) (fun e => edgeVector H q R e)
    (fun e he => (star e he).1) (Real.sqrt_nonneg ((1 + ρ₀) / 2))
    (fun e he => (star e he).2)
  rw [card_incidenceFinset_of_regular regular v, Real.sq_sqrt (by linarith)] at hsum
  push_cast at hsum
  linarith

end Straddle

end Gaussian

end
/-! ## Layouts/Gaussian/Sample.lean -/
section


/-!
# One sample controls every median-layout cut

Apply the second-moment bound to straddles, score windows, and tails. A finite union bound
gives one sample satisfying all estimates needed by the deterministic median-layout lemma.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Finset

/-! ### A good sample -/

section Sample

variable {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- A cubic graph on `h` vertices has `3h/2` edges. -/
theorem card_edgeFinset_of_regular (regular : H.IsRegularOfDegree 3) :
    (#H.edgeFinset : ℝ) = 3 / 2 * Fintype.card W := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [regular.degree_eq, sum_const, card_univ, smul_eq_mul] at hsum
  have : ((Fintype.card W * 3 : ℕ) : ℝ) = ((2 * #H.edgeFinset : ℕ) : ℝ) := by
    exact_mod_cast hsum
  push_cast at this
  linarith

variable (H) in
/-- An event about one edge score. -/
def edgeScoreEvent (q : ℝ) (R : ℕ) (p : ℝ → Prop) (e : Sym2 W) : Set (W → ℝ) :=
  {ω | p (edgeScore H q R ω e)}

omit [DecidableRel H.Adj] in
theorem measurableSet_edgeScoreEvent (q : ℝ) (R : ℕ) {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x}) (e : Sym2 W) :
    MeasurableSet (edgeScoreEvent H q R p e) :=
  measurable_edgeScore H q R e hp

omit [DecidableRel H.Adj] in
theorem dependsOn_edgeScoreEvent (q : ℝ) (R : ℕ) (p : ℝ → Prop) (e : Sym2 W) :
    DependsOn (· ∈ edgeScoreEvent H q R p e) (edgeSupport H R e : Set W) := by
  intro ω ω' h
  simp only [edgeScoreEvent, Set.mem_ofPred_eq]
  rw [edgeScore_congr le_rfl fun i hi => h i hi]

/-- The edge vectors of a graph with large kernel correlations are unit vectors. -/
theorem sum_edgeVector_sq_of_mem (degree : ∀ v, H.degree v ≤ 3) {q : ℝ} (hq0 : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : -1 < ρ₀) (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    {e : Sym2 W} (he : e ∈ H.edgeFinset) : ∑ z, edgeVector H q R e z ^ 2 = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
  have hcorr := hρ.trans (sum_unitKernel_mul_ge H degree hq0 R (SimpleGraph.mem_edgeFinset.mp he))
  exact sum_edgeVector_sq (by rw [pairNormSq_eq]; linarith)

/-- The prefix-cut bound of the median layout, per vertex, with the given parameters. -/
noncomputable def cubicBound (ρ₀ T ε : ℝ) (M : ℕ) : ℝ :=
  max (9 / (2 * T ^ 2) + 3 * ε)
    (straddleBound ρ₀ + 9 / 2 * (2 * T / M) / Real.sqrt (2 * Real.pi) + 4 * ε)

/-- The prefix-cut bound of the median layout, per vertex, when the expected number of vertices
straddling any threshold is at most `μ` per vertex. -/
noncomputable def cubicBoundOfMean (μ T ε : ℝ) (M : ℕ) : ℝ :=
  max (9 / (2 * T ^ 2) + 3 * ε)
    (μ + 9 / 2 * (2 * T / M) / Real.sqrt (2 * Real.pi) + 4 * ε)

/-- The four concentration estimates needed by the deterministic median-layout step. -/
private structure SampleConcentration (q : ℝ) (R : ℕ) (T ε : ℝ) (M : ℕ)
    (ω : W → ℝ) : Prop where
  straddle (i : ℕ) (hi : i < M) :
    ω ∉ deviation univ (straddleEvent H q R (-T + i * (2 * T / M))) (ε * Fintype.card W)
  window (i : ℕ) (hi : i < M) :
    ω ∉ deviation H.edgeFinset
      (edgeScoreEvent H q R (fun x => -T + i * (2 * T / M) ≤ x ∧
        x < -T + i * (2 * T / M) + 2 * T / M)) (ε * Fintype.card W)
  low : ω ∉ deviation H.edgeFinset (edgeScoreEvent H q R (· < -T)) (ε * Fintype.card W)
  high : ω ∉ deviation H.edgeFinset (edgeScoreEvent H q R (T ≤ ·)) (ε * Fintype.card W)

/-- For a large cubic graph some sample satisfies all four concentration estimates: by the
second-moment bound, the deviation events have total probability less than one. -/
private theorem exists_concentrated_sample (regular : H.IsRegularOfDegree 3)
    (q : ℝ) (R : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℕ)
    (large : (3 * M + 3) * (vertexOverlap 3 (R + 1) : ℝ) / ε ^ 2 < Fintype.card W) :
    ∃ ω, SampleConcentration (H := H) q R T ε M ω := by
  classical
  have degree : ∀ v, H.degree v ≤ 3 := fun v => (regular.degree_eq v).le
  set h : ℝ := (Fintype.card W : ℝ)
  set P := gaussPi W
  set Dn : ℝ := (vertexOverlap 3 (R + 1) : ℝ)
  set δ : ℝ := 2 * T / M
  have hhpos : 0 < h := lt_of_le_of_lt (by positivity) large
  set c : ℝ := ε * h with hc
  have hcpos : 0 < c := mul_pos hε hhpos
  have hE := card_edgeFinset_of_regular regular
  -- The thresholds and the four families of events.
  let thr : ℕ → ℝ := fun i => -T + i * δ
  let straddle : ℕ → W → Set (W → ℝ) := fun i => straddleEvent H q R (thr i)
  let window : ℕ → Sym2 W → Set (W → ℝ) := fun i =>
    edgeScoreEvent H q R (fun x => thr i ≤ x ∧ x < thr i + δ)
  let low : Sym2 W → Set (W → ℝ) := edgeScoreEvent H q R (fun x => x < -T)
  let high : Sym2 W → Set (W → ℝ) := edgeScoreEvent H q R (fun x => T ≤ x)
  let bad : Set (W → ℝ) :=
    ((⋃ i ∈ range M,
      (deviation univ (straddle i) c ∪ deviation H.edgeFinset (window i) c)) ∪
      deviation H.edgeFinset low c) ∪ deviation H.edgeFinset high c
  -- Each count deviates from its mean by `c` with probability `O(1/h)`.
  have straddleDev : ∀ i, P.real (deviation univ (straddle i) c) ≤ h * Dn / c ^ 2 := by
    intro i
    have := pi_deviation_le (fun _ : W => gaussianReal 0 1) univ (straddle i)
      (fun v => ball H v (R + 1)) (fun v _ => measurableSet_straddleEvent q R (thr i) v)
      (fun v _ => dependsOn_straddleEvent q R (thr i) v)
      (fun v _ => ball_overlap_le H (by norm_num) degree (R + 1) v) hcpos
    rwa [card_univ] at this
  have edgeDev : ∀ (A : Sym2 W → Set (W → ℝ)), (∀ e, MeasurableSet (A e)) →
      (∀ e, DependsOn (· ∈ A e) (edgeSupport H R e : Set W)) →
      P.real (deviation H.edgeFinset A c) ≤ #H.edgeFinset * Dn / c ^ 2 := by
    intro A hA hdep
    refine (pi_deviation_le (fun _ : W => gaussianReal 0 1) H.edgeFinset A (edgeSupport H R)
      (fun e _ => hA e) (fun e _ => hdep e)
      (fun e he => edge_overlap_le H (by norm_num) degree R he) hcpos).trans ?_
    have : vertexOverlap 3 R ≤ vertexOverlap 3 (R + 1) := by
      unfold vertexOverlap; exact Nat.pow_le_pow_right (by norm_num) (by lia)
    gcongr
    simp only [Dn]
    exact_mod_cast this
  have edgeDev' : ∀ {p : ℝ → Prop}, MeasurableSet {x | p x} →
      P.real (deviation H.edgeFinset (edgeScoreEvent H q R p) c) ≤
        #H.edgeFinset * Dn / c ^ 2 := fun hp =>
    edgeDev _ (fun e => measurableSet_edgeScoreEvent q R hp e)
      (fun e => dependsOn_edgeScoreEvent q R _ e)
  have hbad : P.real bad < 1 := by
    have hunion : P.real bad ≤ ∑ i ∈ range M,
        (h * Dn / c ^ 2 + #H.edgeFinset * Dn / c ^ 2) +
          #H.edgeFinset * Dn / c ^ 2 + #H.edgeFinset * Dn / c ^ 2 := by
      refine (measureReal_union_le _ _).trans (add_le_add ?_
        (edgeDev' (measurableSet_le measurable_const measurable_id)))
      refine (measureReal_union_le _ _).trans (add_le_add ?_
        (edgeDev' (measurableSet_lt measurable_id measurable_const)))
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact (measureReal_union_le _ _).trans (add_le_add (straddleDev i)
        (edgeDev' ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const))))
    rw [sum_const, card_range, nsmul_eq_mul, hE] at hunion
    refine hunion.trans_lt ?_
    have hD : 0 ≤ Dn := by positivity
    have key : (M * (h * Dn / c ^ 2 + 3 / 2 * h * Dn / c ^ 2) + 3 / 2 * h * Dn / c ^ 2 +
        3 / 2 * h * Dn / c ^ 2) = (5 / 2 * M + 3) * Dn / ε ^ 2 / h := by
      rw [hc]; field_simp; ring
    rw [key, div_lt_one hhpos]
    calc (5 / 2 * (M : ℝ) + 3) * Dn / ε ^ 2 ≤ (3 * M + 3) * Dn / ε ^ 2 := by
          gcongr; linarith
      _ < h := large
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one hbad
  simp only [bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  obtain ⟨⟨hmid, hlow⟩, hhigh⟩ := hω
  exact ⟨ω, fun i hi => (hmid i (mem_range.mpr hi)).1,
    fun i hi => (hmid i (mem_range.mpr hi)).2, hlow, hhigh⟩

/-- If every threshold is straddled by at most `h μ` vertices in expectation, some Gaussian
sample yields a median layout all of whose prefixes are crossed by at most
`h · cubicBoundOfMean μ T ε M` edges. -/
theorem exists_good_sample_of_mean (regular : H.IsRegularOfDegree 3) {q : ℝ} (hq0 : 0 ≤ q)
    (R : ℕ) {ρ₀ : ℝ} (hρ₀ : -1 < ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {T ε : ℝ} (hT : 0 < T)
    (hε : 0 < ε) {M : ℕ} (hM : 0 < M)
    (large : (3 * M + 3) * (vertexOverlap 3 (R + 1) : ℝ) / ε ^ 2 < Fintype.card W)
    {μ : ℝ} (hmean : ∀ t, (∑ v, (gaussPi W).real (straddleEvent H q R t v)) ≤
      Fintype.card W * μ) :
    ∃ key : W → ℕ, Function.Injective key ∧ ∀ t : ℕ,
      (#(cutFinset H {w | key w < t}) : ℝ) ≤ Fintype.card W * cubicBoundOfMean μ T ε M := by
  have degree : ∀ v, H.degree v ≤ 3 := fun v => (regular.degree_eq v).le
  set h : ℝ := (Fintype.card W : ℝ)
  set P := gaussPi W
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set δ : ℝ := 2 * T / M with hδ
  have hδpos : 0 < δ := by positivity
  have hhpos : 0 < h := lt_of_le_of_lt (by positivity) large
  set c : ℝ := ε * h with hc
  have hE := card_edgeFinset_of_regular regular
  have unit := fun {e : Sym2 W} (he : e ∈ H.edgeFinset) =>
    sum_edgeVector_sq_of_mem degree hq0 hρ₀ hρ he
  obtain ⟨ω, good⟩ := exists_concentrated_sample regular q R T hε M large
  let thr : ℕ → ℝ := fun i => -T + i * δ
  let straddle : ℕ → W → Set (W → ℝ) := fun i => straddleEvent H q R (thr i)
  let low : Sym2 W → Set (W → ℝ) := edgeScoreEvent H q R (fun x => x < -T)
  let high : Sym2 W → Set (W → ℝ) := edgeScoreEvent H q R (fun x => T ≤ x)
  set X := edgeScore H q R ω
  -- The means of the counts.
  have edgeMean : ∀ {p : ℝ → Prop} {b : ℝ}, (∀ e ∈ H.edgeFinset,
      P.real (edgeScoreEvent H q R p e) ≤ b) →
      ∑ e ∈ H.edgeFinset, P.real (edgeScoreEvent H q R p e) ≤ #H.edgeFinset * b :=
    fun hb => (sum_le_sum hb).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have tailMean : ∀ e ∈ H.edgeFinset, P.real (low e) ≤ 1 / T ^ 2 ∧ P.real (high e) ≤ 1 / T ^ 2 :=
    fun e he => ⟨(measureReal_mono fun ω' hω' => by
      simp only [low, edgeScoreEvent, edgeScore, Set.mem_ofPred_eq] at hω' ⊢
      rw [abs_of_neg (by linarith)]; linarith).trans (gaussPi_tail_le _ (unit he) hT),
      (measureReal_mono fun ω' hω' => by
      simp only [high, edgeScoreEvent, edgeScore, Set.mem_ofPred_eq] at hω' ⊢
      exact hω'.trans (le_abs_self _)).trans (gaussPi_tail_le _ (unit he) hT)⟩
  -- A count below its mean plus `c`, for edges in a tail.
  have tail : ∀ (p : ℝ → Prop) [DecidablePred p],
      (∀ e ∈ H.edgeFinset, P.real (edgeScoreEvent H q R p e) ≤ 1 / T ^ 2) →
      ω ∉ deviation H.edgeFinset (edgeScoreEvent H q R p) c →
      3 * (#{e ∈ H.edgeFinset | p (X e)} : ℝ) ≤ h * (9 / (2 * T ^ 2) + 3 * ε) := by
    intro p _ hmean hdev
    have hcount := card_filter_lt_of_notMem_deviation hdev (fun e => p (X e)) fun e _ hpe => hpe
    have := edgeMean hmean
    calc 3 * (#{e ∈ H.edgeFinset | p (X e)} : ℝ)
        ≤ 3 * (#H.edgeFinset * (1 / T ^ 2) + c) := by linarith
      _ = h * (9 / (2 * T ^ 2) + 3 * ε) := by rw [hE, hc]; field_simp; ring
  have hB1 : h * (9 / (2 * T ^ 2) + 3 * ε) ≤ h * cubicBoundOfMean μ T ε M :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hhpos.le
  have hB2 : h * (μ + 9 / 2 * δ / Real.sqrt (2 * Real.pi) + 4 * ε) ≤
      h * cubicBoundOfMean μ T ε M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hhpos.le
  obtain ⟨key, hinj, hcut⟩ := exists_key_of_edgeScore regular X hδpos M
    (a := -T) (B := h * cubicBoundOfMean μ T ε M)
    ((tail (· < -T) (fun e he => (tailMean e he).1) good.low).trans hB1)
    (by
      have hT' : -T + M * δ = T := by rw [hδ]; field_simp; ring
      rw [hT']
      exact (tail (T ≤ ·) (fun e he => (tailMean e he).2) good.high).trans hB1)
    (by
      intro i hi
      have hScount := card_filter_lt_of_notMem_deviation (good.straddle i hi)
        (fun v => EdgeStraddles H X (-T + i * δ) v) fun v _ hv => hv
      have hWcount := card_filter_lt_of_notMem_deviation (good.window i hi)
        (fun e => -T + i * δ ≤ X e ∧ X e < -T + (i + 1) * δ) fun e _ he =>
          ⟨he.1, by linarith [he.2, hδ]⟩
      have hSmean : ∑ v, P.real (straddle i v) ≤ h * μ := hmean (thr i)
      have hWmean := edgeMean (p := fun x => thr i ≤ x ∧ x < thr i + δ)
        (b := δ / Real.sqrt (2 * Real.pi)) fun e he =>
        gaussPi_window_le _ (unit he) (thr i) hδpos.le
      calc (#{v | EdgeStraddles H X (-T + i * δ) v} : ℝ) +
            3 * #{e ∈ H.edgeFinset | -T + i * δ ≤ X e ∧ X e < -T + (i + 1) * δ}
          ≤ (h * μ + c) +
              3 * (#H.edgeFinset * (δ / Real.sqrt (2 * Real.pi)) + c) := by
            gcongr
            · linarith
            · linarith
        _ = h * (μ + 9 / 2 * δ / Real.sqrt (2 * Real.pi) + 4 * ε) := by
            rw [hE, hc]; ring
        _ ≤ _ := hB2)
  exact ⟨key, hinj, fun t => (hcut t).trans_eq (by ring)⟩

/-- **A good sample.** For a large cubic graph some Gaussian sample yields a median layout all
of whose prefixes are crossed by at most `h · cubicBound ρ₀ T ε M` edges. -/
theorem exists_good_sample (regular : H.IsRegularOfDegree 3) {q : ℝ} (hq0 : 0 ≤ q)
    (R : ℕ) {ρ₀ : ℝ} (hρ₀ : 1 / 8 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {T ε : ℝ} (hT : 0 < T)
    (hε : 0 < ε) {M : ℕ} (hM : 0 < M)
    (large : (3 * M + 3) * (vertexOverlap 3 (R + 1) : ℝ) / ε ^ 2 < Fintype.card W) :
    ∃ key : W → ℕ, Function.Injective key ∧ ∀ t : ℕ,
      (#(cutFinset H {w | key w < t}) : ℝ) ≤ Fintype.card W * cubicBound ρ₀ T ε M := by
  apply exists_good_sample_of_mean regular hq0 R (by linarith) hρ hT hε hM large
  intro t
  have h := sum_le_sum (s := univ) fun v (_ : v ∈ (univ : Finset W)) =>
    measureReal_straddleEvent_le regular hq0 hρ₀ hρ t v
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

end Sample

end Gaussian

end
/-! ## Layouts/Gaussian/Coefficient.lean -/
section


/-!
# The Gaussian coefficient and its numerical bound

The cubic layout coefficient `p = (3/(2π)) arccos ((1 + 2√2)/4)` of Gaussian edge scores is
positive, and the circuit coefficient `1 + 1/(2p)` is at least `114/25 = 4.56`, by rational
bounds on `√2`, `cos`, and `π`.
-/


namespace Gaussian

/-- The cubic layout coefficient of Gaussian edge scores, `(3/(2π)) arccos ((1 + 2√2)/4)`. -/
noncomputable def gaussianCoefficient : ℝ :=
  3 / (2 * Real.pi) * Real.arccos ((1 + 2 * Real.sqrt 2) / 4)

/-- `p` is the straddling bound at the limiting correlation `2√2/3`. -/
theorem gaussianCoefficient_eq :
    gaussianCoefficient = straddleBound (2 * Real.sqrt 2 / 3) := by
  rw [gaussianCoefficient, straddleBound]
  congr 2
  ring

/-- A crude lower bound, `p ≥ 1/20`, from `cos (π/30) ≥ (1 + 2√2)/4`. -/
theorem gaussianCoefficient_ge : 1 / 20 ≤ gaussianCoefficient := by
  have hsqrt : Real.sqrt 2 < 71 / 50 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi4 := Real.pi_le_four
  have hθ : Real.pi / 30 ≤ Real.arccos ((1 + 2 * Real.sqrt 2) / 4) := by
    have hcos : (1 + 2 * Real.sqrt 2) / 4 ≤ Real.cos (Real.pi / 30) := by
      have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 30)
      have hsq : (Real.pi / 30) ^ 2 ≤ (4 / 30) ^ 2 := by gcongr
      linarith
    calc Real.pi / 30 = Real.arccos (Real.cos (Real.pi / 30)) :=
          (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
      _ ≤ _ := Real.arccos_le_arccos hcos
  unfold gaussianCoefficient
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

end Gaussian

end
/-! ## Layouts/Gaussian.lean -/
section


/-!
# Gaussian layouts of cubic graphs

Every large simple cubic graph on `h` vertices has a layout whose prefixes are crossed by at
most `(p + ξ) h + 2` edges, where

`p = (3/(2π)) arccos ((1 + 2√2)/4) ≈ 0.14035`

is `gaussianCoefficient` (`cubicLayoutBound_gaussian`).

**The random layout.** Give each vertex `v` its unit kernel row `x_v` (`Proofs.Layouts.Kernel`):
the normalized vector of distance weights `q ^ dist(v, z)`, truncated at radius `R`. Give each
edge `uv` the unit vector `y_uv` in the direction of `x_u + x_v`. Draw a standard Gaussian vector
`ω` and score each edge by `⟨y_e, ω⟩`. List the vertices by the median of their three edge
scores (`Proofs.Layouts.Median`).

**One vertex.** A vertex straddles a threshold when two of its edge scores fall on opposite
sides. The three edge vectors at `v` have correlation at least `√((1 + ρ)/2)` with `x_v`, where
`ρ` bounds the correlation of adjacent rows; by Sheppard's bound a pair with correlation `ρ'`
is separated with probability at most `arccos ρ' / π`, and the star inequality
(`Proofs.Layouts.Star`) bounds the probability that `v` straddles any fixed threshold by
`(3/(2π)) arccos ((1 + 3ρ)/4)` (`measureReal_straddleEvent_le`).

**All thresholds at once.** Each event depends only on the coordinates of `ω` in a ball of
bounded radius, so each count of events has variance `O(h)` and is within `ε h` of its mean
with probability `1 - O(1/h)` (`Proofs.Layouts.SecondMoment`). For large `h` one sample keeps
the straddling counts at a grid of thresholds, the window counts between them, and the tails
near their means (`exists_good_sample`); the median layout of that sample has every prefix cut
at most `(p_ρ + O(δ) + O(ε) + O(1/T^2)) h`.

**The limit.** As `q` increases to `1/√2` and `R` grows, the adjacent correlation tends to
`2√2/3`, the neighbour correlation of Gaussian waves on the 3-regular tree, and
`(1 + 3 · 2√2/3)/4 = (1 + 2√2)/4`.
-/


namespace Gaussian

open MeasureTheory ProbabilityTheory Finset

/-! ### Parameters -/

/-- **Decay rate and radius.** Every `ρ₀ < 2√2/3` admits a nonnegative decay rate `q` and a
radius `R` such that `ρ₀ ≤ 2q/(1+q²) - 3(2q²)^R`. -/
theorem exists_decay_radius {ρ₀ : ℝ} (hρ₀g : ρ₀ < 2 * Real.sqrt 2 / 3) :
    ∃ (q : ℝ) (R : ℕ), 0 ≤ q ∧ ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R := by
  have h3 : vertexCorrelation 3 = 2 * Real.sqrt 2 / 3 := by norm_num [vertexCorrelation]
  obtain ⟨q, R, hq, hρ⟩ :=
    exists_decay_radius_degree (by norm_num : 2 ≤ 3) (ρ := ρ₀) (by rw [h3]; exact hρ₀g)
  exact ⟨q, R, hq, by simpa using hρ⟩

/-- **Parameters.** For every positive slack some admissible parameters bring the per-vertex
cut bound within that slack of `gaussianCoefficient`. -/
theorem exists_parameters {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (q : ℝ) (R : ℕ) (ρ₀ T ε : ℝ) (M : ℕ), 0 ≤ q ∧ 1 / 8 ≤ ρ₀ ∧
      ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R ∧ 0 < T ∧ 0 < ε ∧ 0 < M ∧
      cubicBound ρ₀ T ε M ≤ gaussianCoefficient + ξ := by
  set g : ℝ := 2 * Real.sqrt 2 / 3 with hg
  have hsqrt_lo : (7 : ℝ) / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  -- A correlation target `ρ₀ < g` with a nearly optimal straddling bound.
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_arccos.comp (by fun_prop : Continuous fun ρ : ℝ => (1 + 3 * ρ) / 4)
      ).continuousAt (x := g)) (Real.pi * ξ / 6) (by positivity)
  set ρ₀ := g - min η (1 / 4) / 2 with hρ₀
  have hmin : 0 < min η (1 / 4) := lt_min hη (by norm_num)
  have hρ₀g : ρ₀ < g := by rw [hρ₀]; linarith
  have hρ₀low : 1 / 8 ≤ ρ₀ := by rw [hρ₀, hg]; linarith [min_le_right η (1 / 4)]
  have hbound : straddleBound ρ₀ ≤ gaussianCoefficient + ξ / 4 := by
    have hdist : dist ρ₀ g < η := by
      rw [Real.dist_eq, hρ₀, abs_of_neg (by linarith)]
      linarith [min_le_left η (1 / 4)]
    have := hcont hdist
    simp only [Function.comp_apply, Real.dist_eq] at this
    have hle := (le_abs_self _).trans this.le
    rw [straddleBound, gaussianCoefficient_eq, ← hg, straddleBound]
    have hpi : 0 < Real.pi := Real.pi_pos
    calc 3 / (2 * Real.pi) * Real.arccos ((1 + 3 * ρ₀) / 4)
        ≤ 3 / (2 * Real.pi) * (Real.arccos ((1 + 3 * g) / 4) + Real.pi * ξ / 6) := by
          gcongr; linarith
      _ = 3 / (2 * Real.pi) * Real.arccos ((1 + 3 * g) / 4) + ξ / 4 := by field_simp; ring
  obtain ⟨q, R, hq0, hρ⟩ := exists_decay_radius hρ₀g
  -- The grid and the deviation slack.
  set ε := min (ξ / 12) (1 / 100) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by norm_num)
  set M : ℕ := ⌈720 / ξ⌉₊ + 1 with hM
  have hMpos : 0 < M := Nat.succ_pos _
  have hMR : 720 / ξ ≤ M := by rw [hM]; push_cast; linarith [Nat.le_ceil (720 / ξ)]
  refine ⟨q, R, ρ₀, 20, ε, M, hq0, hρ₀low, hρ, by norm_num, hεpos, hMpos, ?_⟩
  have hcoef := gaussianCoefficient_ge
  have hMpos' : (0 : ℝ) < M := by exact_mod_cast hMpos
  refine max_le ?_ ?_
  · have : ε ≤ 1 / 100 := min_le_right _ _
    linarith
  · have hεξ : ε ≤ ξ / 12 := min_le_left _ _
    have hsqrtpi : 2 ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.two_le_pi])
    have hgrid : 9 / 2 * (2 * 20 / M) / Real.sqrt (2 * Real.pi) ≤ ξ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc 9 / 2 * (2 * 20 / (M : ℝ)) = 180 / M := by ring
        _ ≤ ξ / 2 := by
            rw [div_le_iff₀ hMpos']
            have := mul_le_mul_of_nonneg_left hMR hξ.le
            rw [mul_div_cancel₀ _ hξ.ne'] at this
            linarith
        _ ≤ ξ / 4 * Real.sqrt (2 * Real.pi) := by nlinarith
    linarith

/-- **Gaussian layouts of cubic graphs.** For every `ξ > 0`, every sufficiently large simple
cubic graph on `h` vertices has a layout whose prefixes are crossed by at most
`(gaussianCoefficient + ξ) h + 2` edges. -/
theorem cubicLayoutBound_gaussian : CubicLayoutBound gaussianCoefficient := by
  intro ξ hξ
  obtain ⟨q, R, ρ₀, T, ε, M, hq0, hρ₀, hρ, hT, hε, hM, hbound⟩ := exists_parameters hξ
  refine ⟨⌈(3 * M + 3) * (vertexOverlap 3 (R + 1) : ℝ) / ε ^ 2⌉₊,
    fun W _ H _ regular large => ?_⟩
  have large' : (3 * M + 3) * (vertexOverlap 3 (R + 1) : ℝ) / ε ^ 2 < Fintype.card W :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast large)
  obtain ⟨key, hinj, hcut⟩ := exists_good_sample regular hq0 R hρ₀ hρ hT hε hM large'
  refine ⟨key, hinj, fun t => (hcut t).trans ?_⟩
  have hh0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hbound hh0]

end Gaussian

end
/-! ## Bridge to the published statement -/

section Bridge

theorem cutSize_eq_card_cutFinset {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (π : Equiv.Perm (Fin h)) (i : ℕ) :
    cutSize H.edgeFinset.val π i =
      (cutFinset H (Finset.univ.filter fun v => (π.symm v).val < i)).card := by
  have h1 : cutFinset H (Finset.univ.filter fun v => (π.symm v).val < i) =
      H.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => xor (decide ((π.symm a).val < i))
        (decide ((π.symm b).val < i)), fun _ _ => Bool.xor_comm _ _⟩ e = true) := by
    ext e
    simp only [cutFinset, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha : (π.symm a).val < i <;> by_cases hb : (π.symm b).val < i <;>
        simp [ha, hb, Sym2.eq_iff] <;>
        first
          | (rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all)
          | exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by omega⟩
          | exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by omega⟩
  rw [h1, Finset.card, Finset.filter_val]
  exact Multiset.countP_eq_card_filter _ _

/-- A layout given by an injective key can be realised as a permutation whose prefix sets are
the key-threshold sets. -/
theorem exists_perm_of_key {h : ℕ} (key : Fin h → ℕ) (hinj : Function.Injective key) :
    ∃ π : Equiv.Perm (Fin h), ∀ i : ℕ, ∃ t : ℕ,
      (Finset.univ.filter fun v => (π.symm v).val < i) = Finset.univ.filter fun w => key w < t := by
  refine ⟨Tuple.sort key, fun i => ?_⟩
  set σ := Tuple.sort key
  have hmono : StrictMono (key ∘ σ) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hinj.comp σ.injective)
  by_cases hi : i < h
  · refine ⟨key (σ ⟨i, hi⟩), ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨j, rfl⟩ := σ.surjective v
    rw [Equiv.symm_apply_apply]
    have := hmono.lt_iff_lt (a := j) (b := ⟨i, hi⟩)
    simpa [Fin.lt_def] using this.symm
  · refine ⟨(Finset.univ.sup key) + 1, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro _
    · exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
    · exact lt_of_lt_of_le (σ.symm v).isLt (not_lt.mp hi)

end Bridge


end CutwidthCircuitLB.Dev49

namespace CutwidthCircuitLB

/-- **Appendix A, cutwidth of simple 3-regular graphs** (verbatim statement). -/
theorem chk_appendix_A_cubic_cutwidth (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ Cξ : ℝ, ∀ (h : ℕ) (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
      H.IsRegularOfDegree 3 → CutwidthLE H.edgeFinset.val ((kappaE + ξ) * h + Cξ) := by
  obtain ⟨N₀, hN⟩ := Dev49.Gaussian.cubicLayoutBound_gaussian ξ hξ
  have hκ : Dev49.Gaussian.gaussianCoefficient = kappaE := rfl
  have hκ0 : 0 ≤ kappaE := by
    unfold kappaE
    refine mul_nonneg (by positivity) (Real.arccos_nonneg _)
  refine ⟨max 2 (3 * N₀ / 2 : ℝ), fun h H _ hreg => ?_⟩
  by_cases hbig : N₀ < h
  · have := hN (Fin h) H hreg (by simpa using hbig)
    obtain ⟨key, hinj, hcut⟩ := this
    obtain ⟨π, hπ⟩ := Dev49.exists_perm_of_key key hinj
    refine ⟨π, fun i _ => ?_⟩
    obtain ⟨t, ht⟩ := hπ i
    rw [Dev49.cutSize_eq_card_cutFinset, ht]
    refine (hcut t).trans ?_
    simp only [Fintype.card_fin, hκ]
    linarith [le_max_left 2 (3 * (N₀ : ℝ) / 2)]
  · rw [not_lt] at hbig
    refine ⟨1, fun i _ => ?_⟩
    have hdeg : (H.edgeFinset.card : ℝ) = 3 * h / 2 := by
      have := H.sum_degrees_eq_twice_card_edges
      rw [Finset.sum_congr rfl (fun v _ => hreg.degree_eq v)] at this
      simp at this
      have : (h * 3 : ℝ) = 2 * H.edgeFinset.card := by exact_mod_cast this
      linarith
    have hle : cutSize H.edgeFinset.val 1 i ≤ H.edgeFinset.card := by
      unfold cutSize
      exact (Multiset.countP_le_card _ _).trans (by simp)
    have hN' : (h : ℝ) ≤ N₀ := by exact_mod_cast hbig
    have h1 : (cutSize H.edgeFinset.val 1 i : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast hle
    have h2 : 0 ≤ (kappaE + ξ) * h := by positivity
    have := le_max_right 2 (3 * (N₀ : ℝ) / 2)
    linarith

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_appendix_A_cubic_cutwidth :=
  @CutwidthCircuitLB.chk_appendix_A_cubic_cutwidth

