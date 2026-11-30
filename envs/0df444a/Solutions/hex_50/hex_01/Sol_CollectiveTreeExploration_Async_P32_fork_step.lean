-- Prove2me | solution 1 for CollectiveTreeExploration.Async.P32.fork_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:45:37.054893+00:00
-- url     : https://prove2.me/submissions/4a706ddf-9953-4524-8c61-40fc3f2643d1

import Mathlib
import Theorems.hex_1c.hex_6e.Thm_CollectiveTreeExploration_Async_lemma_3_1
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Definitions.hex_c5.hex_07.Def_CollectiveTreeExploration_Async_WeightedTree

namespace CollectiveTreeExploration.Async.MINLib
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
variable {T : WTree}
theorem root_mem (hT : T.IsGameTree) : T.root ∈ T.V := by
  obtain ⟨B, hB1, -, -⟩ := hT.positiveTree
  rw [← hB1]; exact B.root.2
theorem par_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.par u ∈ T.V := by
  obtain ⟨B, -, hB2, -⟩ := hT.positiveTree
  rw [← hB2 ⟨u, hu⟩]; exact (B.parent ⟨u, hu⟩).2
theorem par_root (hT : T.IsGameTree) : T.par T.root = T.root := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  have h := hB2 B.root
  rw [B.parent_root, hB1] at h
  exact h.symm
theorem len_pos (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) : 0 < T.len u := by
  obtain ⟨B, hB1, -, hB3⟩ := hT.positiveTree
  rw [← hB3 ⟨u, hu⟩ hur]
  apply B.W_pos
  intro h; apply hur; rw [← hB1, ← h]
theorem exists_dep (hT : T.IsGameTree) : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧
    ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  refine ⟨fun u => if h : u ∈ T.V then B.depth ⟨u, h⟩ else 0, ?_, ?_⟩
  · simp only [root_mem hT, dite_true]
    have : (⟨T.root, root_mem hT⟩ : {v // v ∈ T.V}) = B.root := Subtype.ext hB1.symm
    rw [this, B.depth_root]
  · intro u hu hur
    simp only [hu, par_mem hT hu, dite_true]
    have : (⟨T.par u, par_mem hT hu⟩ : {v // v ∈ T.V}) = B.parent ⟨u, hu⟩ :=
      Subtype.ext (hB2 ⟨u, hu⟩).symm
    rw [this]
    apply B.depth_parent
    intro h; apply hur; rw [← hB1, ← h]
noncomputable def depthFn (T : WTree) : ℕ → ℕ :=
  if h : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧ ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u
  then Classical.choose h else fun _ => 0
theorem depthFn_root (hT : T.IsGameTree) : depthFn T T.root = 0 := by
  have h := exists_dep hT
  unfold depthFn; rw [dif_pos h]; exact (Classical.choose_spec h).1
theorem depthFn_par (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    depthFn T (T.par u) + 1 = depthFn T u := by
  have h := exists_dep hT
  unfold depthFn; rw [dif_pos h]; exact (Classical.choose_spec h).2 u hu hur
theorem depthFn_eq_zero (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    depthFn T u = 0 ↔ u = T.root := by
  constructor
  · intro h; by_contra hne; have := depthFn_par hT hu hne; omega
  · rintro rfl; exact depthFn_root hT
theorem iterate_mem_dep (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (n : ℕ) :
    T.par^[n] u ∈ T.V ∧ depthFn T (T.par^[n] u) = depthFn T u - n := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    refine ⟨par_mem hT h1, ?_⟩
    by_cases hr : T.par^[n] u = T.root
    · rw [hr, par_root hT, depthFn_root hT]
      rw [hr, depthFn_root hT] at h2; omega
    · have := depthFn_par hT h1 hr; omega
theorem iterate_dep_eq_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    T.par^[depthFn T u] u = T.root := by
  obtain ⟨h1, h2⟩ := iterate_mem_dep hT hu (depthFn T u)
  rw [Nat.sub_self] at h2
  exact (depthFn_eq_zero hT h1).1 h2
theorem desc_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.Desc u T.root :=
  ⟨_, iterate_dep_eq_root hT hu⟩
theorem desc_refl (u : ℕ) : T.Desc u u := ⟨0, rfl⟩
theorem desc_par (u : ℕ) : T.Desc u (T.par u) := ⟨1, rfl⟩
theorem desc_trans {a b c : ℕ} (h1 : T.Desc a b) (h2 : T.Desc b c) : T.Desc a c := by
  obtain ⟨m, rfl⟩ := h1; obtain ⟨n, rfl⟩ := h2
  exact ⟨n + m, by rw [Function.iterate_add_apply]⟩
theorem desc_mem (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) : v ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact (iterate_mem_dep hT hu n).1
theorem desc_dep_lt (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) (hne : u ≠ v) :
    depthFn T v < depthFn T u := by
  obtain ⟨n, rfl⟩ := h
  have h2 := (iterate_mem_dep hT hu n).2
  have hn : n ≠ 0 := by rintro rfl; exact hne rfl
  have hur : u ≠ T.root := by
    rintro rfl
    apply hne
    have : ∀ m, T.par^[m] T.root = T.root := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, par_root hT]
    rw [this]
  have := (depthFn_eq_zero hT hu).not.2 hur
  omega
theorem desc_dep_le (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) :
    depthFn T v ≤ depthFn T u := by
  by_cases hne : u = v
  · rw [hne]
  · exact (desc_dep_lt hT hu h hne).le
theorem desc_antisymm (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h1 : T.Desc u v)
    (h2 : T.Desc v u) : u = v := by
  by_contra hne
  have := desc_dep_lt hT hu h1 hne
  have := desc_dep_le hT (desc_mem hT hu h1) h2
  omega
theorem desc_chain {u a b : ℕ} (ha : T.Desc u a) (hb : T.Desc u b) : T.Desc a b ∨ T.Desc b a := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  rcases le_total i j with h | h
  · left; refine ⟨j - i, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  · right; refine ⟨i - j, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
theorem mem_children {u c : ℕ} : c ∈ T.children u ↔ c ∈ T.V ∧ c ≠ u ∧ T.par c = u := by
  unfold WTree.children; simp [Finset.mem_filter]
theorem child_ne_root (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) : c ≠ T.root := by
  rw [mem_children] at hc
  rintro rfl; exact hc.2.1 (by rw [← hc.2.2, par_root hT])
theorem child_dep (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) :
    depthFn T c = depthFn T u + 1 := by
  have h := depthFn_par hT (mem_children.1 hc).1 (child_ne_root hT hc)
  rw [(mem_children.1 hc).2.2] at h; omega
theorem child_mem_V {u c : ℕ} (hc : c ∈ T.children u) : c ∈ T.V := (mem_children.1 hc).1
theorem desc_of_child {u c : ℕ} (hc : c ∈ T.children u) : T.Desc c u := by
  rw [← (mem_children.1 hc).2.2]; exact desc_par c
theorem not_desc_of_child (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) :
    ¬ T.Desc u c := by
  intro h
  have hu : u ∈ T.V := by rw [← (mem_children.1 hc).2.2]; exact par_mem hT (child_mem_V hc)
  have := desc_dep_le hT hu h
  have := child_dep hT hc
  omega
theorem desc_eq_or_child (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) :
    u = v ∨ ∃ c ∈ T.children v, T.Desc u c := by
  have hex : ∃ n, T.par^[n] u = v := h
  by_cases h0 : u = v
  · exact Or.inl h0
  right
  set n := Nat.find hex with hn
  have hspec : T.par^[n] u = v := Nat.find_spec hex
  have hn0 : n ≠ 0 := by intro h'; rw [h'] at hspec; exact h0 hspec
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨T.par^[m] u, ?_, ⟨m, rfl⟩⟩
  rw [mem_children]
  refine ⟨(iterate_mem_dep hT hu m).1, ?_, ?_⟩
  · intro h'; exact Nat.find_min hex (show m < n by omega) h'
  · rw [← Function.iterate_succ_apply' T.par m u, Nat.succ_eq_add_one, ← hm, hspec]
theorem children_desc_unique (hT : T.IsGameTree) {u w c c' : ℕ} (hw : w ∈ T.V)
    (hc : c ∈ T.children u) (hc' : c' ∈ T.children u) (h : T.Desc w c) (h' : T.Desc w c') :
    c = c' := by
  rcases desc_chain h h' with h1 | h1
  · by_contra hne
    have := desc_dep_lt hT (child_mem_V hc) h1 hne
    rw [child_dep hT hc, child_dep hT hc'] at this; omega
  · by_contra hne
    have := desc_dep_lt hT (child_mem_V hc') h1 (Ne.symm hne)
    rw [child_dep hT hc, child_dep hT hc'] at this; omega
theorem mem_leaves {ℓ : ℕ} : ℓ ∈ T.leaves ↔ ℓ ∈ T.V ∧ T.children ℓ = ∅ := by
  unfold WTree.leaves; simp [Finset.mem_filter]
theorem leaves_subset : T.leaves ⊆ T.V := fun _ h => (mem_leaves.1 h).1
theorem desc_leaf (hT : T.IsGameTree) {ℓ w : ℕ} (hℓ : ℓ ∈ T.leaves) (hw : w ∈ T.V)
    (h : T.Desc w ℓ) : w = ℓ := by
  rcases desc_eq_or_child hT hw h with h1 | ⟨c, hc, -⟩
  · exact h1
  · rw [(mem_leaves.1 hℓ).2] at hc; simp at hc
theorem exists_leaf_below (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    ∃ ℓ ∈ T.leaves, T.Desc ℓ u := by
  have hne : (T.V.filter (fun v => T.Desc v u)).Nonempty := ⟨u, by simp [hu, desc_refl]⟩
  obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_max_image _ (depthFn T) hne
  simp only [Finset.mem_filter] at hℓ hmax
  refine ⟨ℓ, mem_leaves.2 ⟨hℓ.1, ?_⟩, hℓ.2⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have := hmax c ⟨child_mem_V hc, desc_trans (desc_of_child hc) hℓ.2⟩
  rw [child_dep hT hc] at this; omega
theorem mem_leavesBelow {u ℓ : ℕ} : ℓ ∈ T.leavesBelow u ↔ ℓ ∈ T.leaves ∧ T.Desc ℓ u := by
  unfold WTree.leavesBelow; simp [Finset.mem_filter]
theorem leaf_desc_root (hT : T.IsGameTree) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : T.Desc ℓ T.root :=
  desc_root hT (leaves_subset hℓ)
theorem tree_induction (hT : T.IsGameTree) {P : ℕ → Prop}
    (h : ∀ u ∈ T.V, (∀ c ∈ T.children u, P c) → P u) : ∀ u ∈ T.V, P u := by
  suffices H : ∀ n, ∀ u ∈ T.V, (T.V.filter (fun v => T.Desc v u)).card = n → P u by
    intro u hu; exact H _ u hu rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    apply h u hu
    intro c hc
    apply ih _ _ c (child_mem_V hc) rfl
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, by simp [hu, desc_refl], ?_⟩
      simp only [Finset.mem_filter, not_and]
      intro _; exact not_desc_of_child hT hc
    · intro v; simp only [Finset.mem_filter]
      exact fun hv => ⟨hv.1, desc_trans hv.2 (desc_of_child hc)⟩
theorem mass_eq (hT : T.IsGameTree) (y : ℕ → ℝ) {u : ℕ} (hu : u ∈ T.V) :
    T.mass y u = y u + ∑ c ∈ T.children u, T.mass y c := by
  unfold WTree.mass
  have hset : T.V.filter (fun v => T.Desc v u) =
      insert u ((T.children u).biUnion (fun c => T.V.filter (fun v => T.Desc v c))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨hw, h⟩
      rcases desc_eq_or_child hT hw h with h1 | ⟨c, hc, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, hc, hw, h2⟩
    · rintro (rfl | ⟨c, hc, hw, h2⟩)
      · exact ⟨hu, desc_refl _⟩
      · exact ⟨hw, desc_trans h2 (desc_of_child hc)⟩
  rw [hset, Finset.sum_insert, Finset.sum_biUnion]
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_filter] at hw hw'
    exact hne (children_desc_unique hT hw.1 hc hc' hw.2 hw'.2)
  · simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro c hc _ h
    exact not_desc_of_child hT hc h
theorem mass_eq_sum_leaves (y : ℕ → ℝ) (hy : ∀ v, v ∉ T.leaves → y v = 0) (u : ℕ) :
    T.mass y u = ∑ ℓ ∈ T.leavesBelow u, y ℓ := by
  unfold WTree.mass WTree.leavesBelow
  symm
  apply Finset.sum_subset
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨leaves_subset hv.1, hv.2⟩
  · intro v hv hv'
    simp only [Finset.mem_filter] at hv hv'
    apply hy; intro h; exact hv' ⟨h, hv.2⟩
theorem mass_leaf (hT : T.IsGameTree) (y : ℕ → ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    T.mass y ℓ = y ℓ := by
  unfold WTree.mass
  have : T.V.filter (fun v => T.Desc v ℓ) = {ℓ} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, h⟩; exact desc_leaf hT hℓ hw h
    · rintro rfl; exact ⟨leaves_subset hℓ, desc_refl _⟩
  rw [this, Finset.sum_singleton]
theorem mass_root_eq (hT : T.IsGameTree) (y : ℕ → ℝ) : T.mass y T.root = ∑ v ∈ T.V, y v := by
  unfold WTree.mass
  congr 1
  ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hw => desc_root hT hw
theorem mass_root_frac (hT : T.IsGameTree) {k : ℕ} {y : ℕ → ℝ} (hy : T.IsFracConfig k y) :
    T.mass y T.root = k := by
  rw [mass_eq_sum_leaves y hy.1, ← hy.2.2]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ℓ; rw [mem_leavesBelow]
  exact ⟨fun h => h.1, fun h => ⟨h, leaf_desc_root hT h⟩⟩
theorem mass_nonneg {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) (u : ℕ) : 0 ≤ T.mass y u :=
  Finset.sum_nonneg (fun v _ => hy v)
theorem mass_le_root (hT : T.IsGameTree) {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) (u : ℕ) :
    T.mass y u ≤ T.mass y T.root := by
  unfold WTree.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v; simp only [Finset.mem_filter]
    exact fun h => ⟨h.1, desc_root hT h.1⟩
  · intro v _ _; exact hy v
theorem le_mass {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) :
    y v ≤ T.mass y u := by
  unfold WTree.mass
  exact Finset.single_le_sum (f := y) (fun w _ => hy w) (by simp [hv, h])
theorem mem_pathVerts {a b w : ℕ} :
    w ∈ T.pathVerts a b ↔ w ∈ T.V ∧ T.Desc a w ∧ T.Desc w b ∧ w ≠ b := by
  unfold WTree.pathVerts; simp [Finset.mem_filter]
theorem mem_pathVerts_root (hT : T.IsGameTree) {a w : ℕ} :
    w ∈ T.pathVerts a T.root ↔ w ∈ T.V ∧ T.Desc a w ∧ w ≠ T.root := by
  rw [mem_pathVerts]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨h1, h2, desc_root hT h1, h4⟩
theorem pathVerts_split (hT : T.IsGameTree) {a b c : ℕ} (ha : a ∈ T.V) (hab : T.Desc a b)
    (hbc : T.Desc b c) :
    T.pathVerts a c = T.pathVerts a b ∪ T.pathVerts b c ∧
      Disjoint (T.pathVerts a b) (T.pathVerts b c) := by
  have hb : b ∈ T.V := desc_mem hT ha hab
  constructor
  · ext w
    simp only [Finset.mem_union, mem_pathVerts]
    constructor
    · rintro ⟨hw, h1, h2, h3⟩
      rcases desc_chain h1 hab with h4 | h4
      · by_cases hwb : w = b
        · subst hwb; exact Or.inr ⟨hw, desc_refl _, h2, h3⟩
        · exact Or.inl ⟨hw, h1, h4, hwb⟩
      · exact Or.inr ⟨hw, h4, h2, h3⟩
    · rintro (⟨hw, h1, h2, h3⟩ | ⟨hw, h1, h2, h3⟩)
      · refine ⟨hw, h1, desc_trans h2 hbc, ?_⟩
        rintro rfl
        exact h3 (desc_antisymm hT hw h2 hbc)
      · exact ⟨hw, desc_trans hab h1, h2, h3⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_pathVerts] at h1 h2
    exact h1.2.2.2 (desc_antisymm hT h1.1 h1.2.2.1 h2.2.1)
theorem pathVerts_insert (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (hab : T.Desc a b)
    (hne : a ≠ b) : T.pathVerts a b = insert a (T.pathVerts (T.par a) b) := by
  ext w
  simp only [Finset.mem_insert, mem_pathVerts]
  constructor
  · rintro ⟨hw, ⟨n, hn⟩, h2, h3⟩
    by_cases hwa : w = a
    · exact Or.inl hwa
    · right
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact absurd hn.symm hwa
        · omega⟩
      exact ⟨hw, ⟨m, by rw [← hn, Function.iterate_succ_apply]⟩, h2, h3⟩
  · rintro (rfl | ⟨hw, h1, h2, h3⟩)
    · exact ⟨ha, desc_refl _, hab, hne⟩
    · exact ⟨hw, desc_trans (desc_par a) h1, h2, h3⟩
theorem pathVerts_self (hT : T.IsGameTree) (a : ℕ) : T.pathVerts a a = ∅ := by
  ext w; simp only [mem_pathVerts, Finset.notMem_empty, iff_false, not_and]
  intro hw h1 h2 h; exact h (desc_antisymm hT hw h2 h1)
end CollectiveTreeExploration.Async.MINLib


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
theorem isGameTree_mk (T : WTree) (hroot : T.root ∈ T.V) (hpar : ∀ v ∈ T.V, T.par v ∈ T.V)
    (hpr : T.par T.root = T.root) (hreach : ∀ v ∈ T.V, ∃ n, T.par^[n] v = T.root)
    (hlen : ∀ v ∈ T.V, v ≠ T.root → 0 < T.len v)
    (hbr : ∀ v ∈ T.V, v ≠ T.root → v ∉ T.leaves → 2 ≤ (T.children v).card) : T.IsGameTree := by
  refine ⟨?_, hbr⟩
  let B : PolylogKServer.HST.WTree {v // v ∈ T.V} :=
    { root := ⟨T.root, hroot⟩
      parent := fun v => ⟨T.par v.1, hpar v.1 v.2⟩
      depth := fun v => Nat.find (hreach v.1 v.2)
      parent_root := Subtype.ext hpr
      depth_root := by
        simp only
        rw [Nat.find_eq_zero]; rfl
      depth_parent := by
        intro v hv
        have hvr : v.1 ≠ T.root := fun h => hv (Subtype.ext h)
        simp only
        have h1 := Nat.find_spec (hreach v.1 v.2)
        have h2 := Nat.find_spec (hreach (T.par v.1) (hpar v.1 v.2))
        set n := Nat.find (hreach v.1 v.2) with hn
        set m := Nat.find (hreach (T.par v.1) (hpar v.1 v.2)) with hm
        have hn0 : n ≠ 0 := by
          intro h0; rw [h0] at h1; exact hvr h1
        have hA : m ≤ n - 1 := by
          apply Nat.find_min'
          rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]; exact h1
        have hB : n ≤ m + 1 := by
          apply Nat.find_min'
          rw [Function.iterate_succ_apply]; exact h2
        omega
      W := fun v => T.len v.1
      W_pos := by
        intro v hv
        exact hlen v.1 v.2 (fun h => hv (Subtype.ext h)) }
  exact ⟨B, rfl, fun v => rfl, fun v _ => rfl⟩
section SetLen
variable (T : WTree) (l : ℕ) (L : ℝ)
theorem setLen_children : (T.setLen l L).children = T.children := rfl
theorem setLen_leaves : (T.setLen l L).leaves = T.leaves := rfl
theorem setLen_Desc : (T.setLen l L).Desc = T.Desc := rfl
theorem setLen_mass : (T.setLen l L).mass = T.mass := rfl
theorem setLen_pathVerts : (T.setLen l L).pathVerts = T.pathVerts := rfl
theorem setLen_isFracConfig : (T.setLen l L).IsFracConfig = T.IsFracConfig := rfl
theorem setLen_isIntConfig : (T.setLen l L).IsIntConfig = T.IsIntConfig := rfl
theorem setLen_InvI : (T.setLen l L).InvI = T.InvI := rfl
theorem setLen_overloaded : (T.setLen l L).overloadedLeaves = T.overloadedLeaves := rfl
theorem setLen_root : (T.setLen l L).root = T.root := rfl
theorem setLen_V : (T.setLen l L).V = T.V := rfl
theorem setLen_setLen (a b : ℝ) : (T.setLen l a).setLen l b = T.setLen l b := by
  unfold WTree.setLen; simp
theorem setLen_self : T.setLen l (T.len l) = T := by
  cases T; unfold WTree.setLen; simp
theorem elongAt_zero : T.elongAt l 0 = T := by
  unfold WTree.elongAt; rw [add_zero, setLen_self]
theorem elongAt_eq (s : ℝ) : T.elongAt l s = T.setLen l (T.len l + s) := rfl
theorem setLen_len_self : (T.setLen l L).len l = L := by
  unfold WTree.setLen; simp
theorem setLen_len_ne {v : ℕ} (hv : v ≠ l) : (T.setLen l L).len v = T.len v := by
  unfold WTree.setLen; simp [hv]
variable {T} {l} {L}
theorem isGameTree_setLen (hT : T.IsGameTree) (hL : l ∈ T.V → l ≠ T.root → 0 < L) :
    (T.setLen l L).IsGameTree := by
  apply isGameTree_mk
  · show T.root ∈ T.V; exact root_mem hT
  · intro v hv; exact par_mem hT hv
  · show T.par T.root = T.root; exact par_root hT
  · intro v hv; exact ⟨_, iterate_dep_eq_root hT hv⟩
  · intro v hv hvr
    by_cases hvl : v = l
    · subst hvl; rw [setLen_len_self]; exact hL hv hvr
    · rw [setLen_len_ne _ _ _ hvl]; exact len_pos hT hv hvr
  · intro v hv hvr hvl; exact hT.branching v hv hvr hvl
theorem isGameTree_elongAt (hT : T.IsGameTree) {s : ℝ} (hs : 0 ≤ s) :
    (T.elongAt l s).IsGameTree := by
  apply isGameTree_setLen hT
  intro hl hlr
  have := len_pos hT hl hlr; linarith
end SetLen
section Fork
variable {T : WTree} {l m : ℕ} {δ : ℝ}
theorem lt_fresh {v : ℕ} (hv : v ∈ T.V) : v < T.fresh := by
  unfold WTree.fresh
  have := Finset.le_sup (f := id) hv
  simp only [id] at this; omega
theorem mem_forkLabels {w : ℕ} : w ∈ T.forkLabels m ↔ T.fresh ≤ w ∧ w < T.fresh + m := by
  unfold WTree.forkLabels
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨w - T.fresh, by omega, by omega⟩
theorem not_fresh_of_mem {v : ℕ} (hv : v ∈ T.V) : ¬ (T.fresh ≤ v ∧ v < T.fresh + m) := by
  have := lt_fresh hv; omega
theorem forkLabels_disj : Disjoint T.V (T.forkLabels m) := by
  rw [Finset.disjoint_left]; intro v hv hv'
  exact not_fresh_of_mem hv (mem_forkLabels.1 hv')
theorem fork_V : (T.fork l m δ).V = T.V ∪ T.forkLabels m := rfl
theorem fork_root : (T.fork l m δ).root = T.root := rfl
theorem fork_par_of_mem {v : ℕ} (hv : v ∈ T.V) : (T.fork l m δ).par v = T.par v := by
  show (if T.fresh ≤ v ∧ v < T.fresh + m then l else T.par v) = T.par v
  rw [if_neg (not_fresh_of_mem hv)]
theorem fork_par_fresh {w : ℕ} (hw : w ∈ T.forkLabels m) : (T.fork l m δ).par w = l := by
  show (if T.fresh ≤ w ∧ w < T.fresh + m then l else T.par w) = l
  rw [if_pos (mem_forkLabels.1 hw)]
theorem fork_len_of_mem {v : ℕ} (hv : v ∈ T.V) : (T.fork l m δ).len v = T.len v := by
  show (if T.fresh ≤ v ∧ v < T.fresh + m then δ else T.len v) = T.len v
  rw [if_neg (not_fresh_of_mem hv)]
theorem fork_len_fresh {w : ℕ} (hw : w ∈ T.forkLabels m) : (T.fork l m δ).len w = δ := by
  show (if T.fresh ≤ w ∧ w < T.fresh + m then δ else T.len w) = δ
  rw [if_pos (mem_forkLabels.1 hw)]
theorem fork_iter_of_mem (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (n : ℕ) :
    (T.fork l m δ).par^[n] v = T.par^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fork_par_of_mem hv]
    exact ih (par_mem hT hv)
theorem fork_desc_of_mem (hT : T.IsGameTree) {v u : ℕ} (hv : v ∈ T.V) :
    (T.fork l m δ).Desc v u ↔ T.Desc v u := by
  unfold WTree.Desc; simp only [fork_iter_of_mem hT hv]
theorem fork_desc_fresh (hT : T.IsGameTree) (hl : l ∈ T.V) {w u : ℕ} (hw : w ∈ T.forkLabels m) :
    (T.fork l m δ).Desc w u ↔ u = w ∨ T.Desc l u := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n =>
      right
      rw [Function.iterate_succ_apply, fork_par_fresh hw, fork_iter_of_mem hT hl] at hn
      exact ⟨n, hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, fork_par_fresh hw, fork_iter_of_mem hT hl, hn]
theorem fork_children_l (hT : T.IsGameTree) (hl : l ∈ T.leaves) :
    (T.fork l m δ).children l = T.forkLabels m := by
  have hlV := leaves_subset hl
  ext w
  rw [mem_children, fork_V, Finset.mem_union]
  constructor
  · rintro ⟨hw | hw, hwl, hp⟩
    · rw [fork_par_of_mem hw] at hp
      have : w ∈ T.children l := mem_children.2 ⟨hw, hwl, hp⟩
      rw [(mem_leaves.1 hl).2] at this; simp at this
    · exact hw
  · intro hw
    refine ⟨Or.inr hw, ?_, fork_par_fresh hw⟩
    rintro rfl; exact not_fresh_of_mem hlV (mem_forkLabels.1 hw)
theorem fork_children_fresh (hT : T.IsGameTree) (hl : l ∈ T.V) {w : ℕ} (hw : w ∈ T.forkLabels m) :
    (T.fork l m δ).children w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_children, fork_V, Finset.mem_union] at hc
  obtain ⟨hc | hc, hcw, hp⟩ := hc
  · rw [fork_par_of_mem hc] at hp
    have := par_mem hT hc; rw [hp] at this
    exact not_fresh_of_mem this (mem_forkLabels.1 hw)
  · rw [fork_par_fresh hc] at hp
    rw [← hp] at hw; exact not_fresh_of_mem hl (mem_forkLabels.1 hw)
theorem fork_children_other (hT : T.IsGameTree) {v : ℕ} (hvl : v ≠ l) (hv : v ∈ T.V) :
    (T.fork l m δ).children v = T.children v := by
  ext c
  rw [mem_children, mem_children, fork_V, Finset.mem_union]
  constructor
  · rintro ⟨hc | hc, hcv, hp⟩
    · rw [fork_par_of_mem hc] at hp; exact ⟨hc, hcv, hp⟩
    · rw [fork_par_fresh hc] at hp; exact absurd hp.symm hvl
  · rintro ⟨hc, hcv, hp⟩
    exact ⟨Or.inl hc, hcv, by rw [fork_par_of_mem hc, hp]⟩
theorem fork_leaves (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 1 ≤ m) :
    (T.fork l m δ).leaves = T.leaves.erase l ∪ T.forkLabels m := by
  have hlV := leaves_subset hl
  ext v
  rw [mem_leaves, fork_V, Finset.mem_union, Finset.mem_union, Finset.mem_erase, mem_leaves]
  constructor
  · rintro ⟨hv | hv, hc⟩
    · by_cases hvl : v = l
      · subst hvl
        rw [fork_children_l hT hl] at hc
        have : T.fresh ∈ T.forkLabels m := mem_forkLabels.2 ⟨le_refl _, by omega⟩
        rw [hc] at this; simp at this
      · rw [fork_children_other hT hvl hv] at hc
        exact Or.inl ⟨hvl, hv, hc⟩
    · exact Or.inr hv
  · rintro (⟨hvl, hv, hc⟩ | hv)
    · exact ⟨Or.inl hv, by rw [fork_children_other hT hvl hv]; exact hc⟩
    · exact ⟨Or.inr hv, fork_children_fresh hT hlV hv⟩
theorem mem_fork_leaves (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 1 ≤ m) {v : ℕ} :
    v ∈ (T.fork l m δ).leaves ↔ (v ∈ T.leaves ∧ v ≠ l) ∨ v ∈ T.forkLabels m := by
  rw [fork_leaves hT hl hm, Finset.mem_union, Finset.mem_erase]; tauto
theorem isGameTree_fork (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 2 ≤ m) (hδ : 0 < δ) :
    (T.fork l m δ).IsGameTree := by
  have hlV := leaves_subset hl
  apply isGameTree_mk
  · show T.root ∈ T.V ∪ T.forkLabels m; exact Finset.mem_union_left _ (root_mem hT)
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [fork_par_of_mem hv]; exact Finset.mem_union_left _ (par_mem hT hv)
    · rw [fork_par_fresh hv]; exact Finset.mem_union_left _ hlV
  · show (T.fork l m δ).par T.root = T.root
    rw [fork_par_of_mem (root_mem hT)]; exact par_root hT
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact ⟨_, by rw [fork_iter_of_mem hT hv]; exact iterate_dep_eq_root hT hv⟩
    · refine ⟨depthFn T l + 1, ?_⟩
      rw [Function.iterate_succ_apply, fork_par_fresh hv, fork_iter_of_mem hT hlV]
      exact iterate_dep_eq_root hT hlV
  · intro v hv hvr
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [fork_len_of_mem hv]; exact len_pos hT hv hvr
    · rw [fork_len_fresh hv]; exact hδ
  · intro v hv hvr hvl
    rcases Finset.mem_union.1 hv with hv | hv
    · by_cases hvl' : v = l
      · subst hvl'; rw [fork_children_l hT hl]
        unfold WTree.forkLabels
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
        exact hm
      · rw [fork_children_other hT hvl' hv]
        apply hT.branching v hv hvr
        intro hvL; apply hvl; rw [mem_fork_leaves hT hl (by omega)]; exact Or.inl ⟨hvL, hvl'⟩
    · exfalso; apply hvl; rw [mem_fork_leaves hT hl (by omega)]; exact Or.inr hv
theorem fork_mass_of_mem (hT : T.IsGameTree) (hl : l ∈ T.V) (z : ℕ → ℝ) {u : ℕ} (hu : u ∈ T.V) :
    (T.fork l m δ).mass z u = T.mass z u +
      if T.Desc l u then ∑ w ∈ T.forkLabels m, z w else 0 := by
  unfold WTree.mass
  rw [fork_V, Finset.filter_union, Finset.sum_union]
  · congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, (fork_desc_of_mem hT hv).1 h⟩
      · rintro ⟨hv, h⟩; exact ⟨hv, (fork_desc_of_mem hT hv).2 h⟩
    · split_ifs with h
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hw; exact (fork_desc_fresh hT hl hw).2 (Or.inr h)
      · apply Finset.sum_eq_zero
        intro w hw
        simp only [Finset.mem_filter] at hw
        exfalso
        rcases (fork_desc_fresh hT hl hw.1).1 hw.2 with h' | h'
        · subst h'; exact not_fresh_of_mem hu (mem_forkLabels.1 hw.1)
        · exact h h'
  · exact Finset.disjoint_filter_filter forkLabels_disj
theorem fork_mass_fresh (hT : T.IsGameTree) (hl : l ∈ T.V) (z : ℕ → ℝ) {w : ℕ}
    (hw : w ∈ T.forkLabels m) : (T.fork l m δ).mass z w = z w := by
  unfold WTree.mass
  rw [Finset.sum_eq_single w]
  · intro v hv hvw
    simp only [Finset.mem_filter, fork_V, Finset.mem_union] at hv
    exfalso
    rcases hv with ⟨hv | hv, h⟩
    · rw [fork_desc_of_mem hT hv] at h
      have := desc_mem hT hv h
      exact not_fresh_of_mem this (mem_forkLabels.1 hw)
    · rcases (fork_desc_fresh hT hl hv).1 h with h' | h'
      · exact hvw h'.symm
      · have := desc_mem hT hl h'
        exact not_fresh_of_mem this (mem_forkLabels.1 hw)
  · intro h; exfalso; apply h
    simp only [Finset.mem_filter, fork_V, Finset.mem_union]
    exact ⟨Or.inr hw, ⟨0, rfl⟩⟩
theorem fork_pathVerts_of_mem (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) :
    (T.fork l m δ).pathVerts v T.root = T.pathVerts v T.root := by
  ext w
  rw [mem_pathVerts, mem_pathVerts, fork_V, Finset.mem_union]
  constructor
  · rintro ⟨hw | hw, h1, h2, h3⟩
    · exact ⟨hw, (fork_desc_of_mem hT hv).1 h1, (fork_desc_of_mem hT hw).1 h2, h3⟩
    · exfalso
      have := desc_mem hT hv ((fork_desc_of_mem hT hv).1 h1)
      exact not_fresh_of_mem this (mem_forkLabels.1 hw)
  · rintro ⟨hw, h1, h2, h3⟩
    exact ⟨Or.inl hw, (fork_desc_of_mem hT hv).2 h1, (fork_desc_of_mem hT hw).2 h2, h3⟩
theorem fork_pathVerts_fresh (hT : T.IsGameTree) (hl : l ∈ T.V) {w : ℕ}
    (hw : w ∈ T.forkLabels m) :
    (T.fork l m δ).pathVerts w T.root = insert w (T.pathVerts l T.root) := by
  have hwr : w ≠ T.root := fun h => not_fresh_of_mem (root_mem hT) (h ▸ mem_forkLabels.1 hw)
  ext u
  rw [mem_pathVerts, Finset.mem_insert, mem_pathVerts, fork_V, Finset.mem_union,
    fork_desc_fresh hT hl hw]
  constructor
  · rintro ⟨hu | hu, h1 | h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hu, h1, (fork_desc_of_mem hT hu).1 h2, h3⟩
    · exact Or.inl h1
    · exfalso; have := desc_mem hT hl h1
      exact not_fresh_of_mem this (mem_forkLabels.1 hu)
  · rintro (rfl | ⟨hu, h1, h2, h3⟩)
    · refine ⟨Or.inr hw, Or.inl rfl, ?_, hwr⟩
      exact (fork_desc_fresh hT hl hw).2 (Or.inr (desc_root hT hl))
    · exact ⟨Or.inl hu, Or.inr h1, (fork_desc_of_mem hT hu).2 h2, h3⟩
end Fork
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section Repair
variable {T : WTree} {k : ℕ}
theorem toReal_apply (x : ℕ → ℕ) (v : ℕ) : WTree.toReal x v = (x v : ℝ) := rfl
theorem mem_overloaded {y : ℕ → ℝ} {x : ℕ → ℕ} {ℓ : ℕ} :
    ℓ ∈ T.overloadedLeaves y x ↔ ℓ ∈ T.leaves ∧ (3 / 2 : ℝ) ≤ (x ℓ : ℝ) - y ℓ := by
  unfold WTree.overloadedLeaves; simp [Finset.mem_filter]
theorem overloaded_empty_iff {y : ℕ → ℝ} {x : ℕ → ℕ} :
    T.overloadedLeaves y x = ∅ ↔ ∀ ℓ ∈ T.leaves, (x ℓ : ℝ) < y ℓ + 3 / 2 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h ℓ hℓ
    have := h ℓ; rw [mem_overloaded] at this; push Not at this
    have := this hℓ; linarith
  · intro h ℓ hℓ
    rw [mem_overloaded] at hℓ
    have := h ℓ hℓ.1; linarith [hℓ.2]
theorem isFrac_of_isInt {x : ℕ → ℕ} (hx : T.IsIntConfig k x) :
    T.IsFracConfig k (WTree.toReal x) := by
  refine ⟨fun v hv => by simp [toReal_apply, hx.1 v hv], fun v => by simp [toReal_apply], ?_⟩
  simp only [toReal_apply]; exact_mod_cast hx.2.2
theorem moveOne_apply (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (v : ℕ) :
    WTree.moveOne x a b v = if v = b then x b + 1 else if v = a then x a - 1 else x v := by
  unfold WTree.moveOne
  by_cases hvb : v = b
  · subst hvb; simp [Function.update, Ne.symm hab]
  · by_cases hva : v = a
    · subst hva; simp [Function.update, hvb]
    · simp [Function.update, hvb, hva]
theorem moveOne_sum_real (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (s : Finset ℕ) (ha : a ∈ s)
    (hb : b ∈ s) (hxa : 1 ≤ x a) :
    ∑ v ∈ s, ((WTree.moveOne x a b v : ℕ) : ℝ) = ∑ v ∈ s, (x v : ℝ) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add a b hab]
  · rw [moveOne_apply x hab, moveOne_apply x hab, if_neg hab, if_pos rfl, if_pos rfl]
    push_cast [Nat.cast_sub hxa]; ring
  · intro c _ hc; rw [moveOne_apply x hab, if_neg hc.2, if_neg hc.1]; ring
  · intro h; exact absurd ha h
  · intro h; exact absurd hb h
theorem moveOne_isInt {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hxa : 2 ≤ x a) :
    T.IsIntConfig k (WTree.moveOne x a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hva : v ≠ a := fun h => hv (h ▸ ha)
    have hvb : v ≠ b := fun h => hv (h ▸ hb)
    rw [moveOne_apply x hab, if_neg hvb, if_neg hva]; exact hx.1 v hv
  · intro ℓ hℓ
    rw [moveOne_apply x hab]
    split_ifs with h1 h2
    · omega
    · omega
    · exact hx.2.1 ℓ hℓ
  · have := moveOne_sum_real x hab T.leaves ha hb (by omega)
    have h2 : ((∑ v ∈ T.leaves, WTree.moveOne x a b v : ℕ) : ℝ) = ((∑ v ∈ T.leaves, x v : ℕ) : ℝ) := by
      push_cast; exact this
    have h3 := Nat.cast_injective h2
    rw [h3]; exact hx.2.2
noncomputable def repQ (T : WTree) (y : ℕ → ℝ) (x : ℕ → ℕ) : ℝ :=
  ∑ ℓ ∈ T.leaves, ((x ℓ : ℝ) - y ℓ) ^ 2
theorem repQ_nonneg (y : ℕ → ℝ) (x : ℕ → ℕ) : 0 ≤ repQ T y x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem repQ_moveOne (y : ℕ → ℝ) (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (ha : a ∈ T.leaves)
    (hb : b ∈ T.leaves) (hxa : (3 / 2 : ℝ) ≤ (x a : ℝ) - y a) (hxb : (x b : ℝ) < y b)
    (hxa1 : 1 ≤ x a) :
    repQ T y (WTree.moveOne x a b) + 1 ≤ repQ T y x := by
  unfold repQ
  have : ∑ ℓ ∈ T.leaves, (((WTree.moveOne x a b ℓ : ℕ) : ℝ) - y ℓ) ^ 2 -
      ∑ ℓ ∈ T.leaves, ((x ℓ : ℝ) - y ℓ) ^ 2 =
      ((((x a - 1 : ℕ)) : ℝ) - y a) ^ 2 - ((x a : ℝ) - y a) ^ 2 +
      ((((x b + 1 : ℕ)) : ℝ) - y b) ^ 2 - ((x b : ℝ) - y b) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add a b hab]
    · rw [moveOne_apply x hab, moveOne_apply x hab, if_neg hab, if_pos rfl, if_pos rfl]; ring
    · intro c _ hc; rw [moveOne_apply x hab, if_neg hc.2, if_neg hc.1]; ring
    · intro h; exact absurd ha h
    · intro h; exact absurd hb h
  push_cast [Nat.cast_sub hxa1] at this
  nlinarith [this]
theorem isFrac_zero_of_not_leaf {y : ℕ → ℝ} (hy : T.IsFracConfig k y) {v : ℕ}
    (hv : v ∉ T.leaves) : y v = 0 := hy.1 v hv
theorem exists_underloaded_child (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ}
    (hy0 : ∀ v, v ∉ T.leaves → y v = 0) (hx0 : ∀ v, v ∉ T.leaves → x v = 0)
    {c : ℕ} (hc : c ∈ T.V) (hcl : c ∉ T.leaves)
    (hlt : T.mass (WTree.toReal x) c < T.mass y c) :
    ((T.children c).filter (fun u => T.mass (WTree.toReal x) u < T.mass y u)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  rw [mass_eq hT _ hc, mass_eq hT _ hc, toReal_apply, hx0 c hcl, hy0 c hcl] at hlt
  have : ∑ u ∈ T.children c, T.mass y u ≤ ∑ u ∈ T.children c, T.mass (WTree.toReal x) u :=
    Finset.sum_le_sum (fun u hu => not_lt.1 (hne hu))
  simp at hlt; linarith
theorem pathVerts_child (hT : T.IsGameTree) {c v : ℕ} (hc : c ∈ T.children v) :
    T.pathVerts c v = {c} := by
  have hcV := child_mem_V hc
  have hcv : c ≠ v := (mem_children.1 hc).2.1
  rw [pathVerts_insert hT hcV (desc_of_child hc) hcv, (mem_children.1 hc).2.2,
    pathVerts_self hT]
  rfl
theorem descend_spec (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ}
    (hy0 : ∀ v, v ∉ T.leaves → y v = 0) (hx0 : ∀ v, v ∉ T.leaves → x v = 0) :
    ∀ n v, v ∈ T.V → (T.V.filter (fun w => T.Desc w v)).card < n →
      (v ∈ T.leaves ∨
        ((T.children v).filter (fun u => T.mass (WTree.toReal x) u < T.mass y u)).Nonempty) →
      ∃ ℓ', T.descend y x n v = some ℓ' ∧ ℓ' ∈ T.leaves ∧ T.Desc ℓ' v ∧
        (v ∈ T.leaves → ℓ' = v) ∧ (v ∉ T.leaves → (x ℓ' : ℝ) < y ℓ') ∧
        ∀ u ∈ T.pathVerts ℓ' v, T.mass (WTree.toReal x) u < T.mass y u := by
  intro n
  induction n with
  | zero => intro v _ h; omega
  | succ n ih =>
    intro v hv hcard hgood
    by_cases hvl : v ∈ T.leaves
    · refine ⟨v, ?_, hvl, desc_refl v, fun _ => rfl, fun h => absurd hvl h, ?_⟩
      · unfold WTree.descend; rw [if_pos hvl]
      · intro u hu; rw [pathVerts_self hT] at hu; simp at hu
    · have hU := hgood.resolve_left hvl
      set U := (T.children v).filter (fun u => T.mass (WTree.toReal x) u < T.mass y u) with hUdef
      set c := U.min' hU with hc
      have hcU : c ∈ U := Finset.min'_mem U hU
      rw [hUdef, Finset.mem_filter] at hcU
      have hcV := child_mem_V hcU.1
      have hcard' : (T.V.filter (fun w => T.Desc w c)).card < n := by
        have : (T.V.filter (fun w => T.Desc w c)).card <
            (T.V.filter (fun w => T.Desc w v)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v, by simp [hv, desc_refl], ?_⟩
            simp only [Finset.mem_filter, not_and]
            intro _; exact not_desc_of_child hT hcU.1
          · intro w; simp only [Finset.mem_filter]
            exact fun hw => ⟨hw.1, desc_trans hw.2 (desc_of_child hcU.1)⟩
        omega
      have hgood' : c ∈ T.leaves ∨
          ((T.children c).filter (fun u => T.mass (WTree.toReal x) u < T.mass y u)).Nonempty := by
        by_cases hcl : c ∈ T.leaves
        · exact Or.inl hcl
        · exact Or.inr (exists_underloaded_child hT hy0 hx0 hcV hcl hcU.2)
      obtain ⟨ℓ', h1, h2, h3, h4, h5, h6⟩ := ih c hcV hcard' hgood'
      refine ⟨ℓ', ?_, h2, desc_trans h3 (desc_of_child hcU.1), fun h => absurd h hvl, ?_, ?_⟩
      · unfold WTree.descend; rw [if_neg hvl]; simp only []
        rw [dif_pos hU]; exact h1
      · intro _
        by_cases hcl : c ∈ T.leaves
        · have := h4 hcl; subst this
          have := hcU.2; rwa [mass_leaf hT _ hcl, mass_leaf hT _ hcl] at this
        · exact h5 hcl
      · intro u hu
        rw [(pathVerts_split hT (leaves_subset h2) h3 (desc_of_child hcU.1)).1,
          pathVerts_child hT hcU.1, Finset.mem_union, Finset.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact h6 u hu
        · exact hcU.2
theorem repairStep_stable {y : ℕ → ℝ} {x : ℕ → ℕ} (h : T.overloadedLeaves y x = ∅) :
    T.repairStep y x = some x := by
  unfold WTree.repairStep; rw [dif_neg (by rw [h]; simp)]
theorem firstAnc_exists (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ} (hy : T.IsFracConfig k y)
    (hx : T.IsIntConfig k x) {ℓ : ℕ} (hℓ : ℓ ∈ T.V) :
    ∃ n : ℕ, T.mass (WTree.toReal x) (T.par^[n] ℓ) - T.mass y (T.par^[n] ℓ) < 3 / 2 :=
  ⟨depthFn T ℓ, by
    rw [iterate_dep_eq_root hT hℓ, mass_root_frac hT (isFrac_of_isInt hx), mass_root_frac hT hy]
    norm_num⟩
theorem repairStep_move (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ} (hy : T.IsFracConfig k y)
    (hx : T.IsIntConfig k x) (h : (T.overloadedLeaves y x).Nonempty) :
    ∃ ℓ ℓ' v, ℓ ∈ T.overloadedLeaves y x ∧ ℓ' ∈ T.leaves ∧ (x ℓ' : ℝ) < y ℓ' ∧ ℓ ≠ ℓ' ∧
      v ∈ T.V ∧ T.Desc ℓ v ∧ T.Desc ℓ' v ∧
      (∀ u ∈ T.pathVerts ℓ v, (3 / 2 : ℝ) ≤ T.mass (WTree.toReal x) u - T.mass y u) ∧
      (∀ u ∈ T.pathVerts ℓ' v, T.mass (WTree.toReal x) u < T.mass y u) ∧
      T.repairStep y x = some (WTree.moveOne x ℓ ℓ') := by
  set ℓ := (T.overloadedLeaves y x).min' h with hℓdef
  have hℓ : ℓ ∈ T.overloadedLeaves y x := Finset.min'_mem _ h
  have hℓL := (mem_overloaded.1 hℓ).1
  have hℓV := leaves_subset hℓL
  have hv := firstAnc_exists hT hy hx hℓV
  set N := Nat.find hv with hNdef
  set v := T.par^[N] ℓ with hvdef
  have hspec : T.mass (WTree.toReal x) v - T.mass y v < 3 / 2 := Nat.find_spec hv
  have hmin : ∀ i < N, (3 / 2 : ℝ) ≤ T.mass (WTree.toReal x) (T.par^[i] ℓ) -
      T.mass y (T.par^[i] ℓ) := fun i hi => not_lt.1 (Nat.find_min hv hi)
  have hdℓ : (3 / 2 : ℝ) ≤ T.mass (WTree.toReal x) ℓ - T.mass y ℓ := by
    rw [mass_leaf hT _ hℓL, mass_leaf hT _ hℓL, toReal_apply]; exact (mem_overloaded.1 hℓ).2
  have hN0 : N ≠ 0 := by
    intro h0; rw [hvdef, h0] at hspec; simp only [Function.iterate_zero, id] at hspec; linarith
  set u := T.par^[N - 1] ℓ with hudef
  have hpu : T.par u = v := by
    rw [hudef, hvdef, ← Function.iterate_succ_apply' T.par, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
  have hdu := hmin (N - 1) (by omega)
  have huV : u ∈ T.V := (iterate_mem_dep hT hℓV _).1
  have hvV : v ∈ T.V := (iterate_mem_dep hT hℓV _).1
  have huv : u ≠ v := by intro h'; rw [← hudef, h'] at hdu; linarith
  have huc : u ∈ T.children v := mem_children.2 ⟨huV, huv, hpu⟩
  have hvl : v ∉ T.leaves := by
    intro h'; rw [(mem_leaves.1 h').2] at huc; simp at huc
  have hU : ((T.children v).filter
      (fun c => T.mass (WTree.toReal x) c < T.mass y c)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have e1 := mass_eq hT (WTree.toReal x) hvV
    have e2 := mass_eq hT y hvV
    rw [toReal_apply, hx.1 v hvl] at e1
    rw [hy.1 v hvl] at e2
    have hsum : ∑ c ∈ T.children v, (T.mass (WTree.toReal x) c - T.mass y c) =
        T.mass (WTree.toReal x) v - T.mass y v := by
      rw [Finset.sum_sub_distrib, e1, e2]; simp
    rw [← Finset.add_sum_erase _ _ huc] at hsum
    have : 0 ≤ ∑ c ∈ (T.children v).erase u, (T.mass (WTree.toReal x) c - T.mass y c) :=
      Finset.sum_nonneg (fun c hc => by
        have := hne (Finset.mem_of_mem_erase hc); linarith)
    linarith
  have hcard : (T.V.filter (fun w => T.Desc w v)).card < T.V.card + 1 := by
    have := Finset.card_filter_le T.V (fun w => T.Desc w v); omega
  obtain ⟨ℓ', h1, h2, h3, -, h5, h6⟩ :=
    descend_spec hT hy.1 hx.1 (T.V.card + 1) v hvV hcard (Or.inr hU)
  have hlt := h5 hvl
  have hne : ℓ ≠ ℓ' := by
    intro h'; have := (mem_overloaded.1 hℓ).2; rw [h'] at this; linarith
  refine ⟨ℓ, ℓ', v, hℓ, h2, hlt, hne, hvV, ⟨N, rfl⟩, h3, ?_, h6, ?_⟩
  · intro w hw
    rw [mem_pathVerts] at hw
    obtain ⟨hwV, ⟨i, hi⟩, hwv, hwne⟩ := hw
    by_cases hiN : i < N
    · rw [← hi]; exact hmin i hiN
    · exfalso; apply hwne
      apply desc_antisymm hT hwV hwv
      refine ⟨i - N, ?_⟩
      rw [hvdef, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hi]
  · unfold WTree.repairStep
    rw [dif_pos h]
    rw [dif_pos hv]
    dsimp only
    rw [show T.par^[Nat.find hv] ((T.overloadedLeaves y x).min' h) = v from rfl, h1]
theorem responseEnd_append (x : ℕ → ℕ) (zs : List (ℕ → ℕ)) (z : ℕ → ℕ) :
    responseEnd x (zs ++ [z]) = z := by
  unfold responseEnd; simp
theorem responseEnd_nil (x : ℕ → ℕ) : responseEnd x [] = x := rfl
theorem responseEnd_cons (x z : ℕ → ℕ) (zs : List (ℕ → ℕ)) :
    responseEnd x (z :: zs) = responseEnd z zs := by
  unfold responseEnd; rw [List.getLast?_cons]; rfl
theorem repairTrace_succ {y : ℕ → ℝ} {x : ℕ → ℕ} {n : ℕ} {zs : List (ℕ → ℕ)} {z : ℕ → ℕ}
    (h1 : T.repairTrace y x n = some zs) (h2 : T.repairStep y (responseEnd x zs) = some z) :
    T.repairTrace y x (n + 1) = some (zs ++ [z]) := by
  simp [WTree.repairTrace, h1, h2]
theorem two_le_of_overloaded {y : ℕ → ℝ} {x : ℕ → ℕ} (hy : ∀ v, 0 ≤ y v) {ℓ : ℕ}
    (hℓ : ℓ ∈ T.overloadedLeaves y x) : 2 ≤ x ℓ := by
  have h := (mem_overloaded.1 hℓ).2
  have := hy ℓ
  by_contra hc; push Not at hc
  have : (x ℓ : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hc
  linarith
theorem repair_trace_inv (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ} (hy : T.IsFracConfig k y)
    (hx : T.IsIntConfig k x) : ∀ n, ∃ zs, T.repairTrace y x n = some zs ∧
      T.IsIntConfig k (responseEnd x zs) ∧ (∀ z ∈ zs, T.IsIntConfig k z) ∧
      (T.overloadedLeaves y (responseEnd x zs) = ∅ ∨
        repQ T y (responseEnd x zs) + n ≤ repQ T y x) := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl, hx, by simp, Or.inr (by simp [responseEnd_nil])⟩
  | succ n ih =>
    obtain ⟨zs, h1, he, hall, hor⟩ := ih
    set e := responseEnd x zs with hedef
    by_cases hs : T.overloadedLeaves y e = ∅
    · refine ⟨zs ++ [e], repairTrace_succ h1 (repairStep_stable hs), ?_, ?_, ?_⟩
      · rw [responseEnd_append]; exact he
      · intro z hz; rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hall z hz
        · exact he
      · left; rw [responseEnd_append]; exact hs
    · have hne : (T.overloadedLeaves y e).Nonempty := Finset.nonempty_iff_ne_empty.2 hs
      obtain ⟨ℓ, ℓ', v, hℓ, hℓ', hlt, hneq, -, -, -, -, -, hstep⟩ := repairStep_move hT hy he hne
      have h2 := two_le_of_overloaded hy.2.1 hℓ
      have hnew := moveOne_isInt he hneq (mem_overloaded.1 hℓ).1 hℓ' h2
      refine ⟨zs ++ [WTree.moveOne e ℓ ℓ'], repairTrace_succ h1 hstep, ?_, ?_, ?_⟩
      · rw [responseEnd_append]; exact hnew
      · intro z hz; rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hall z hz
        · exact hnew
      · right; rw [responseEnd_append]
        have hq := repQ_moveOne y e hneq (mem_overloaded.1 hℓ).1 hℓ' (mem_overloaded.1 hℓ).2 hlt
          (by omega)
        rcases hor with hor | hor
        · exact absurd hor hs
        · push_cast; linarith
theorem repair_spec (hT : T.IsGameTree) {y : ℕ → ℝ} {x : ℕ → ℕ} (hy : T.IsFracConfig k y)
    (hx : T.IsIntConfig k x) :
    ∃ n, T.repairTrace y x n = some (T.repairMoves y x) ∧
      T.IsIntConfig k (T.repairAll y x) ∧ T.overloadedLeaves y (T.repairAll y x) = ∅ ∧
      (∀ z ∈ T.repairMoves y x, T.IsIntConfig k z) := by
  have hex : ∃ n : ℕ, ∃ zs, T.repairTrace y x n = some zs ∧
      T.overloadedLeaves y (responseEnd x zs) = ∅ := by
    refine ⟨⌈repQ T y x⌉₊ + 1, ?_⟩
    obtain ⟨zs, h1, -, -, hor⟩ := repair_trace_inv hT hy hx (⌈repQ T y x⌉₊ + 1)
    refine ⟨zs, h1, ?_⟩
    rcases hor with hor | hor
    · exact hor
    · exfalso
      have := repQ_nonneg (T := T) y (responseEnd x zs)
      have := Nat.le_ceil (repQ T y x)
      push_cast at hor; linarith
  obtain ⟨zs0, h0, he, hall, -⟩ := repair_trace_inv hT hy hx (Nat.find hex)
  obtain ⟨zs1, h1, hs1⟩ := Nat.find_spec hex
  rw [h0] at h1; cases h1
  have hmoves : T.repairMoves y x = zs0 := by
    unfold WTree.repairMoves; rw [dif_pos hex, h0]; rfl
  refine ⟨Nat.find hex, by rw [hmoves]; exact h0, ?_, ?_, ?_⟩
  · unfold WTree.repairAll; rw [hmoves]; exact he
  · unfold WTree.repairAll; rw [hmoves]; exact hs1
  · rw [hmoves]; exact hall
end Repair
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section Mono
variable {T : WTree} {k : ℕ}
theorem fracMin_isFrac (hk : 2 ≤ k) (hT : T.IsGameTree) : T.IsFracConfig k (T.fracMin k) :=
  (Aux.fracMin_static k hk T hT).1.1
theorem fracMin_pos (hk : 2 ≤ k) (hT : T.IsGameTree) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    0 < T.fracMin k ℓ :=
  (Aux.fracMin_static k hk T hT).2.2.1 ℓ hℓ
theorem l_mem_pathVerts (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.V) (hlr : l ≠ T.root) :
    l ∈ T.pathVerts l T.root := by
  rw [mem_pathVerts_root hT]; exact ⟨hl, desc_refl l, hlr⟩
theorem leaf_not_mem_pathVerts (hT : T.IsGameTree) {l ℓ : ℕ} (hl : l ∈ T.V)
    (hℓ : ℓ ∈ T.leaves) (hne : ℓ ≠ l) : ℓ ∉ T.pathVerts l T.root := by
  intro h
  rw [mem_pathVerts] at h
  exact hne (desc_leaf hT hℓ hl h.2.1).symm
theorem setLen_deriv (hk : 2 ≤ k) (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) {L : ℝ} (hL : 0 < L) :
    ∃ D : ℕ → ℝ, (∀ v, HasDerivAt (fun L' : ℝ => (T.setLen l L').fracMin k v) (D v) L) ∧
      (∀ ℓ ∈ T.leaves, ℓ ≠ l → 0 ≤ D ℓ) ∧ D l ≤ 0 := by
  have hTL : (T.setLen l L).IsGameTree := isGameTree_setLen hT (fun _ _ => hL)
  obtain ⟨-, -, h3⟩ := lemma_3_1 k hk (T.setLen l L) hTL
  obtain ⟨hd, hneg, hpos⟩ := h3 l hl hlr
  refine ⟨(T.setLen l L).ydot k l, ?_, ?_, ?_⟩
  · intro v
    have := hd v
    simp only [setLen_setLen, setLen_len_self] at this
    exact this
  · intro ℓ hℓ hne
    have := hpos ℓ (leaves_subset hℓ) (leaf_not_mem_pathVerts hT (leaves_subset hl) hℓ hne)
    rwa [mass_leaf hTL _ hℓ] at this
  · have := hneg l (l_mem_pathVerts hT (leaves_subset hl) hlr)
    rwa [mass_leaf hTL _ hl] at this
theorem elong_mono (hk : 2 ≤ k) (hT : T.IsGameTree) {l : ℕ} (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) :
    (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → ∀ ℓ ∈ T.leaves, ℓ ≠ l →
      (T.elongAt l s).fracMin k ℓ ≤ (T.elongAt l s').fracMin k ℓ) ∧
    (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → (T.elongAt l s').fracMin k l ≤ (T.elongAt l s).fracMin k l) ∧
    (∀ v : ℕ, ∀ s : ℝ, 0 ≤ s → ContinuousAt (fun u : ℝ => (T.elongAt l u).fracMin k v) s) := by
  have hl0 : 0 < T.len l := len_pos hT (leaves_subset hl) hlr
  set F : ℕ → ℝ → ℝ := fun v L => (T.setLen l L).fracMin k v with hF
  have hcont : ∀ v, ContinuousOn (F v) (Set.Ioi 0) := by
    intro v L hL
    obtain ⟨D, hD, -, -⟩ := setLen_deriv hk hT hl hlr (L := L) hL
    exact (hD v).continuousAt.continuousWithinAt
  have hmono : ∀ ℓ ∈ T.leaves, ℓ ≠ l → MonotoneOn (F ℓ) (Set.Ioi 0) := by
    intro ℓ hℓ hne
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (hcont ℓ)
      (f' := fun L => if h : 0 < L then (setLen_deriv hk hT hl hlr h).choose ℓ else 0)
    · intro L hL
      rw [interior_Ioi] at hL
      have hL' : 0 < L := hL
      rw [dif_pos hL']
      exact ((setLen_deriv hk hT hl hlr hL').choose_spec.1 ℓ).hasDerivWithinAt
    · intro L hL
      rw [interior_Ioi] at hL
      have hL' : 0 < L := hL
      rw [dif_pos hL']
      exact (setLen_deriv hk hT hl hlr hL').choose_spec.2.1 ℓ hℓ hne
  have hanti : AntitoneOn (F l) (Set.Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) (hcont l)
      (f' := fun L => if h : 0 < L then (setLen_deriv hk hT hl hlr h).choose l else 0)
    · intro L hL
      rw [interior_Ioi] at hL
      have hL' : 0 < L := hL
      rw [dif_pos hL']
      exact ((setLen_deriv hk hT hl hlr hL').choose_spec.1 l).hasDerivWithinAt
    · intro L hL
      rw [interior_Ioi] at hL
      have hL' : 0 < L := hL
      rw [dif_pos hL']
      exact (setLen_deriv hk hT hl hlr hL').choose_spec.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro s s' hs hss' ℓ hℓ hne
    exact hmono ℓ hℓ hne (show (0:ℝ) < T.len l + s by linarith)
      (show (0:ℝ) < T.len l + s' by linarith) (by linarith)
  · intro s s' hs hss'
    exact hanti (show (0:ℝ) < T.len l + s by linarith)
      (show (0:ℝ) < T.len l + s' by linarith) (by linarith)
  · intro v s hs
    have hL : 0 < T.len l + s := by linarith
    obtain ⟨D, hD, -, -⟩ := setLen_deriv hk hT hl hlr hL
    have h1 : ContinuousAt (F v) (T.len l + s) := (hD v).continuousAt
    have h2 : ContinuousAt (fun u : ℝ => T.len l + u) s :=
      (continuous_const.add continuous_id).continuousAt
    exact ContinuousAt.comp (g := F v) h1 h2
end Mono
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section Elong
variable {T : WTree} {k : ℕ} {l : ℕ}
theorem leaf_le_k {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : x ℓ ≤ k := by
  rw [← hx.2.2]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓ
theorem elongPhase_zero (x : ℕ → ℕ) :
    T.elongPhase k l x 0 = some (0, (T.elongAt l 0).repairMin k x) := rfl
theorem elongPhase_succ_some {x : ℕ → ℕ} {j : ℕ} {s' : ℝ} {x' : ℕ → ℕ}
    (h : T.elongPhase k l x (j + 1) = some (s', x')) :
    ∃ sj xj, T.elongPhase k l x j = some (sj, xj) ∧
      (∃ u : ℝ, sj < u ∧
        ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) xj).Nonempty) ∧
      s' = sInf {u : ℝ | sj < u ∧
          ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) xj).Nonempty} ∧
      x' = (T.elongAt l s').repairMin k xj := by
  cases hj : T.elongPhase k l x j with
  | none => simp [WTree.elongPhase, hj] at h
  | some p =>
    obtain ⟨sj, xj⟩ := p
    simp only [WTree.elongPhase, hj] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨sj, xj, rfl, hc, h1.symm, by rw [← h2, h1]⟩
theorem elongPhase_succ_none {x : ℕ → ℕ} {j : ℕ} {sj : ℝ} {xj : ℕ → ℕ}
    (hj : T.elongPhase k l x j = some (sj, xj))
    (hc : ¬ ∃ u : ℝ, sj < u ∧
        ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) xj).Nonempty) :
    T.elongPhase k l x (j + 1) = none := by
  simp only [WTree.elongPhase, hj]; rw [if_neg hc]
theorem elongPhase_succ_of_none {x : ℕ → ℕ} {j : ℕ} (hj : T.elongPhase k l x j = none) :
    T.elongPhase k l x (j + 1) = none := by
  simp only [WTree.elongPhase, hj]
theorem elongPhase_succ_of {x : ℕ → ℕ} {j : ℕ} {sj : ℝ} {xj : ℕ → ℕ}
    (hj : T.elongPhase k l x j = some (sj, xj))
    (hc : ∃ u : ℝ, sj < u ∧
        ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) xj).Nonempty) :
    ∃ s' x', T.elongPhase k l x (j + 1) = some (s', x') := by
  simp only [WTree.elongPhase, hj]; rw [if_pos hc]; exact ⟨_, _, rfl⟩
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
include hk hT hl hlr
theorem only_l {s0 s : ℝ} (hs0 : 0 ≤ s0) (hs : s0 ≤ s) {z : ℕ → ℕ}
    (hst : (T.elongAt l s0).overloadedLeaves ((T.elongAt l s0).fracMin k) z = ∅) {ℓ : ℕ}
    (hℓ : ℓ ∈ (T.elongAt l s).overloadedLeaves ((T.elongAt l s).fracMin k) z) : ℓ = l := by
  by_contra hne
  rw [mem_overloaded] at hℓ
  rw [overloaded_empty_iff] at hst
  have h1 := hst ℓ hℓ.1
  have h2 := (elong_mono hk hT hl hlr).1 s0 s hs0 hs ℓ hℓ.1 hne
  linarith [hℓ.2]
theorem next_phase {s0 : ℝ} (hs0 : 0 ≤ s0) {z : ℕ → ℕ}
    (hst : (T.elongAt l s0).overloadedLeaves ((T.elongAt l s0).fracMin k) z = ∅)
    (hex : ∃ u : ℝ, s0 < u ∧
        ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) z).Nonempty) :
    let s' := sInf {u : ℝ | s0 < u ∧
          ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) z).Nonempty}
    s0 < s' ∧ (3 / 2 : ℝ) ≤ (z l : ℝ) - (T.elongAt l s').fracMin k l ∧
      ∀ u, s0 < u → u < s' →
        (T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) z = ∅ := by
  intro s'
  set S := {u : ℝ | s0 < u ∧
          ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) z).Nonempty} with hS
  have hbdd : BddBelow S := ⟨s0, fun u hu => le_of_lt hu.1⟩
  have hne : S.Nonempty := hex
  set A := Set.Ici s0 ∩ (fun u => (T.elongAt l u).fracMin k l) ⁻¹' Set.Iic ((z l : ℝ) - 3 / 2)
    with hA
  have hcont : ContinuousOn (fun u => (T.elongAt l u).fracMin k l) (Set.Ici s0) := by
    intro u hu
    exact ((elong_mono hk hT hl hlr).2.2 l u (le_trans hs0 hu)).continuousWithinAt
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hSA : S ⊆ A := by
    intro u hu
    obtain ⟨ℓ, hℓ⟩ := hu.2
    have hℓl := only_l hk hT hl hlr hs0 (le_of_lt hu.1) hst hℓ
    rw [hℓl, mem_overloaded] at hℓ
    refine ⟨le_of_lt hu.1, ?_⟩
    show (T.elongAt l u).fracMin k l ≤ (z l : ℝ) - 3 / 2
    linarith [hℓ.2]
  have hmem : s' ∈ A := hAc.closure_subset_iff.2 hSA (csInf_mem_closure hne hbdd)
  have hlt : s0 < s' := by
    rcases eq_or_lt_of_le (show s0 ≤ s' from hmem.1) with h | h
    · exfalso
      have h2 : (T.elongAt l s').fracMin k l ≤ (z l : ℝ) - 3 / 2 := hmem.2
      rw [← h] at h2
      rw [overloaded_empty_iff] at hst
      have := hst l hl; linarith
    · exact h
  refine ⟨hlt, ?_, ?_⟩
  · have h2 : (T.elongAt l s').fracMin k l ≤ (z l : ℝ) - 3 / 2 := hmem.2
    linarith
  · intro u hu1 hu2
    by_contra hne'
    have : u ∈ S := ⟨hu1, Finset.nonempty_iff_ne_empty.2 hne'⟩
    have := csInf_le hbdd this
    linarith
theorem phase_inv {x : ℕ → ℕ} (hx : T.IsIntConfig k x) :
    ∀ j sj xj, T.elongPhase k l x j = some (sj, xj) →
      0 ≤ sj ∧ T.IsIntConfig k xj ∧
      (T.elongAt l sj).overloadedLeaves ((T.elongAt l sj).fracMin k) xj = ∅ ∧ xj l + j ≤ k := by
  intro j
  induction j with
  | zero =>
    intro sj xj h
    rw [elongPhase_zero] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hT0 := isGameTree_elongAt (l := l) hT (le_refl (0:ℝ))
    obtain ⟨_, -, h1, h2, -⟩ := repair_spec hT0 (fracMin_isFrac hk hT0) (x := x) hx
    unfold WTree.repairMin
    exact ⟨le_refl _, h1, h2, by simpa using leaf_le_k h1 hl⟩
  | succ j ih =>
    intro s' x' h
    obtain ⟨sj, xj, hj, hc, hs', hx'⟩ := elongPhase_succ_some h
    obtain ⟨hsj, hxj, hstj, hbj⟩ := ih sj xj hj
    obtain ⟨hlt, hov, -⟩ := next_phase hk hT hl hlr hsj hstj hc
    rw [← hs'] at hlt hov
    have hT' := isGameTree_elongAt (l := l) hT (le_of_lt (lt_of_le_of_lt hsj hlt))
    obtain ⟨_, -, h1, h2, -⟩ := repair_spec hT' (fracMin_isFrac hk hT') (x := xj) hxj
    unfold WTree.repairMin at hx'
    rw [← hx'] at h1 h2
    refine ⟨by linarith, h1, h2, ?_⟩
    rw [overloaded_empty_iff] at h2
    have := h2 l hl
    have h3 : (x' l : ℝ) < xj l := by linarith
    have h4 : x' l < xj l := by exact_mod_cast h3
    omega
theorem phase_none {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {j : ℕ} (hj : k ≤ j) :
    T.elongPhase k l x j = none := by
  cases h : T.elongPhase k l x j with
  | none => rfl
  | some p =>
    obtain ⟨sj, xj⟩ := p
    obtain ⟨-, h1, -, h3⟩ := phase_inv hk hT hl hlr hx j sj xj h
    have := h1.2.1 l hl; omega
theorem inforce_exists {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j, T.PhaseInForce k l x s j := by
  let Q : ℕ → Prop := fun j => ∃ sj xj, T.elongPhase k l x j = some (sj, xj) ∧ sj ≤ s
  have hQ0 : Q 0 := ⟨0, _, elongPhase_zero x, hs⟩
  set J := Nat.findGreatest Q k with hJ
  have hQJ : Q J := Nat.findGreatest_spec (Nat.zero_le k) hQ0
  obtain ⟨sj, xj, hj, hsj⟩ := hQJ
  refine ⟨J, sj, xj, hj, hsj, ?_⟩
  intro s'' x'' h''
  by_contra hle; push Not at hle
  have hJk : J + 1 ≤ k := by
    by_contra hc; push Not at hc
    rw [phase_none hk hT hl hlr hx (by omega : k ≤ J + 1)] at h''; simp at h''
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self J) hJk ⟨s'', x'', h'', hle⟩
theorem inforce_stable {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {s : ℝ} {j : ℕ} {sj : ℝ}
    {xj : ℕ → ℕ} (hj : T.elongPhase k l x j = some (sj, xj)) (hsj : sj ≤ s)
    (hnext : ∀ s' x', T.elongPhase k l x (j + 1) = some (s', x') → s < s') :
    T.IsIntConfig k xj ∧
      (T.elongAt l s).overloadedLeaves ((T.elongAt l s).fracMin k) xj = ∅ := by
  obtain ⟨hsj0, h1, h2, -⟩ := phase_inv hk hT hl hlr hx j sj xj hj
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le hsj with h | h
  · rw [← h]; exact h2
  · by_cases hc : ∃ u : ℝ, sj < u ∧
        ((T.elongAt l u).overloadedLeaves ((T.elongAt l u).fracMin k) xj).Nonempty
    · obtain ⟨s', x', h'⟩ := elongPhase_succ_of hj hc
      have hlt := hnext s' x' h'
      obtain ⟨sj', xj', hj', -, hs', -⟩ := elongPhase_succ_some h'
      rw [hj] at hj'
      simp only [Option.some.injEq, Prod.mk.injEq] at hj'
      obtain ⟨rfl, rfl⟩ := hj'
      obtain ⟨-, -, h3⟩ := next_phase hk hT hl hlr hsj0 h2 hc
      rw [← hs'] at h3
      exact h3 s h hlt
    · push Not at hc
      exact hc s h
theorem elongTrajectory_eq {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j sj xj, T.elongPhase k l x j = some (sj, xj) ∧ sj ≤ s ∧
      (∀ s' x', T.elongPhase k l x (j + 1) = some (s', x') → s < s') ∧
      T.elongTrajectory k l x s = xj := by
  have hex := inforce_exists hk hT hl hlr hx hs
  obtain ⟨sj, xj, hj, hsj, hnext⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, sj, xj, hj, hsj, hnext, ?_⟩
  unfold WTree.elongTrajectory
  rw [dif_pos hex, hj]
theorem elong_traj {x : ℕ → ℕ} (hx : T.IsIntConfig k x) {s : ℝ} (hs : 0 ≤ s) :
    T.IsIntConfig k (T.elongTrajectory k l x s) ∧
      (T.elongAt l s).overloadedLeaves ((T.elongAt l s).fracMin k)
        (T.elongTrajectory k l x s) = ∅ := by
  obtain ⟨j, sj, xj, hj, hsj, hnext, he⟩ := elongTrajectory_eq hk hT hl hlr hx hs
  rw [he]; exact inforce_stable hk hT hl hlr hx hj hsj hnext
end Elong
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section Fork
variable {T : WTree} {k : ℕ} {l m : ℕ}
noncomputable def forkY (T : WTree) (l m : ℕ) (Z : ℕ → ℝ) : ℕ → ℝ := fun w =>
  if T.fresh ≤ w ∧ w < T.fresh + m then Z l / m else if w = l then 0 else Z w
theorem sum_forkLabels (f : ℕ → ℝ) :
    ∑ w ∈ T.forkLabels m, f w = ∑ i ∈ Finset.range m, f (T.fresh + i) := by
  unfold WTree.forkLabels
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
theorem sum_forkLabels_nat (f : ℕ → ℕ) :
    ∑ w ∈ T.forkLabels m, f w = ∑ i ∈ Finset.range m, f (T.fresh + i) := by
  unfold WTree.forkLabels
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
theorem card_forkLabels : (T.forkLabels m).card = m := by
  unfold WTree.forkLabels
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
theorem root_leaf_only (hT : T.IsGameTree) (hrl : T.root ∈ T.leaves) {ℓ : ℕ} (hℓ : ℓ ∈ T.V) :
    ℓ = T.root := by
  by_contra hne
  rcases desc_eq_or_child hT hℓ (desc_root hT hℓ) with h | ⟨c, hc, -⟩
  · exact hne h
  · rw [(mem_leaves.1 hrl).2] at hc; simp at hc
theorem forkY_mass (hT : T.IsGameTree) (hl : l ∈ T.V) (hm : 1 ≤ m) (Z : ℕ → ℝ) (δ : ℝ)
    {u : ℕ} (hu : u ∈ T.V) : (T.fork l m δ).mass (forkY T l m Z) u = T.mass Z u := by
  rw [fork_mass_of_mem hT hl _ hu]
  have h1 : T.mass (forkY T l m Z) u = T.mass Z u - if T.Desc l u then Z l else 0 := by
    unfold WTree.mass
    rw [Finset.sum_congr rfl (g := fun v => Z v - if v = l then Z l else 0)]
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      congr 1
      simp only [Finset.mem_filter, hl, true_and]
    · intro v hv
      simp only [Finset.mem_filter] at hv
      unfold forkY
      rw [if_neg (not_fresh_of_mem hv.1)]
      split_ifs with h
      · subst h; ring
      · ring
  have h2 : ∑ w ∈ T.forkLabels m, forkY T l m Z w = Z l := by
    rw [Finset.sum_congr rfl (g := fun _ => Z l / m)]
    · rw [Finset.sum_const, card_forkLabels, nsmul_eq_mul]
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    · intro w hw; unfold forkY; rw [if_pos (mem_forkLabels.1 hw)]
  rw [h1, h2]; split_ifs <;> ring
theorem forkY_isFrac (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 1 ≤ m) {Z : ℕ → ℝ}
    (hZ : T.IsFracConfig k Z) (δ : ℝ) : (T.fork l m δ).IsFracConfig k (forkY T l m Z) := by
  have hlV := leaves_subset hl
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_fork_leaves hT hl hm] at hw
    unfold forkY
    rw [if_neg (fun h => hw (Or.inr (mem_forkLabels.2 h)))]
    split_ifs with h
    · rfl
    · exact hZ.1 w (fun h' => hw (Or.inl ⟨h', h⟩))
  · intro w; unfold forkY
    have := hZ.2.1 l
    split_ifs
    · positivity
    · rfl
    · exact hZ.2.1 w
  · rw [fork_leaves hT hl hm, Finset.sum_union]
    · have e1 : ∑ w ∈ T.leaves.erase l, forkY T l m Z w = ∑ w ∈ T.leaves.erase l, Z w :=
        Finset.sum_congr rfl (fun w hw => by
          rw [Finset.mem_erase] at hw; unfold forkY
          rw [if_neg (not_fresh_of_mem (leaves_subset hw.2)), if_neg hw.1])
      have e2 : ∑ w ∈ T.forkLabels m, forkY T l m Z w = Z l := by
        rw [Finset.sum_congr rfl (g := fun _ => Z l / m)]
        · rw [Finset.sum_const, card_forkLabels, nsmul_eq_mul]
          have : (m : ℝ) ≠ 0 := by positivity
          field_simp
        · intro w hw; unfold forkY; rw [if_pos (mem_forkLabels.1 hw)]
      rw [e1, e2, Finset.sum_erase_add _ _ hl]; exact hZ.2.2
    · rw [Finset.disjoint_left]
      intro w hw hw'
      exact not_fresh_of_mem (leaves_subset (Finset.mem_of_mem_erase hw)) (mem_forkLabels.1 hw')
theorem rpow_split (a b s : ℝ) (e : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    s * (a / b) ^ e = s * b ^ (-e) * a ^ e := by
  rw [Real.div_rpow ha hb.le, Real.rpow_neg hb.le]; ring
theorem fork_fracMin (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 2 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) :
    (T.fork l m δ).fracMin k =
      forkY T l m ((T.setLen l (T.len l + δ * (m : ℝ) ^ (-eps k))).fracMin k) := by
  have hlV := leaves_subset hl
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by positivity
  have hc : 0 < δ * (m : ℝ) ^ (-eps k) := mul_pos hδ (Real.rpow_pos_of_pos hmpos _)
  set TL := T.setLen l (T.len l + δ * (m : ℝ) ^ (-eps k)) with hTLdef
  have hTL : TL.IsGameTree := isGameTree_setLen hT (fun hlV hlr => by
    have := len_pos hT hlV hlr; linarith)
  set Z := TL.fracMin k with hZdef
  have hZ : T.IsFracConfig k Z := fracMin_isFrac hk hTL
  have hZpos : ∀ ℓ ∈ T.leaves, 0 < Z ℓ := fun ℓ hℓ => fracMin_pos hk hTL hℓ
  have hF := isGameTree_fork hT hl hm hδ
  symm
  apply (Aux.fracMin_static k hk _ hF).2.2.2.2 _ (forkY_isFrac hT hl hm1 hZ δ)
  · intro ℓ hℓ
    rw [mem_fork_leaves hT hl hm1] at hℓ
    unfold forkY
    rcases hℓ with ⟨hℓ, hne⟩ | hℓ
    · rw [if_neg (not_fresh_of_mem (leaves_subset hℓ)), if_neg hne]; exact hZpos ℓ hℓ
    · rw [if_pos (mem_forkLabels.1 hℓ)]; exact div_pos (hZpos l hl) hmpos
  · refine ⟨δ * (Z l / m) ^ eps k +
      ∑ u ∈ T.pathVerts l T.root, T.len u * (T.mass Z u) ^ eps k, ?_⟩
    have hpathV : ∀ u ∈ T.V, (T.fork l m δ).len u *
        ((T.fork l m δ).mass (forkY T l m Z) u) ^ eps k = T.len u * (T.mass Z u) ^ eps k := by
      intro u huV
      rw [fork_len_of_mem huV, forkY_mass hT hlV hm1 Z δ huV]
    have hpathT : ∀ u ∈ T.pathVerts l T.root, (T.fork l m δ).len u *
        ((T.fork l m δ).mass (forkY T l m Z) u) ^ eps k = T.len u * (T.mass Z u) ^ eps k :=
      fun u hu => hpathV u (mem_pathVerts.1 hu).1
    intro ℓ hℓ
    rw [mem_fork_leaves hT hl hm1] at hℓ
    rw [fork_root]
    rcases hℓ with ⟨hℓ, hne⟩ | hℓ
    · 
      have hlr : l ≠ T.root := by
        intro h; rw [h] at hl hne
        exact hne (root_leaf_only hT hl (leaves_subset hℓ))
      have hℓV := leaves_subset hℓ
      rw [fork_pathVerts_of_mem hT hℓV]
      rw [Finset.sum_congr rfl (fun u hu => hpathV u (mem_pathVerts.1 hu).1)]
      have hFO := (Aux.fracMin_static k hk TL hTL).2.2.2.1
      have e1 : ∑ u ∈ T.pathVerts ℓ T.root, TL.len u * (T.mass Z u) ^ eps k =
          TL.Phi k Z / k := hFO ℓ hℓ
      have e2 : ∑ u ∈ T.pathVerts l T.root, TL.len u * (T.mass Z u) ^ eps k =
          TL.Phi k Z / k := hFO l hl
      rw [Finset.sum_congr rfl (g := fun u => T.len u * (T.mass Z u) ^ eps k)] at e1
      · rw [Finset.sum_congr rfl (g := fun u => T.len u * (T.mass Z u) ^ eps k +
          if u = l then δ * (m : ℝ) ^ (-eps k) * (T.mass Z u) ^ eps k else 0)] at e2
        · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ l,
            if_pos (l_mem_pathVerts hT hlV hlr), mass_leaf hT _ hl] at e2
          rw [rpow_split _ _ _ _ (hZ.2.1 l) hmpos]
          linarith
        · intro u _
          rw [hTLdef]
          by_cases hul : u = l
          · subst hul; rw [setLen_len_self, if_pos rfl]; ring
          · rw [setLen_len_ne _ _ _ hul, if_neg hul]; ring
      · intro u hu
        have hul : u ≠ l := by
          intro h; rw [h, mem_pathVerts] at hu
          exact hne (desc_leaf hT hl hℓV hu.2.1)
        rw [hTLdef, setLen_len_ne _ _ _ hul]
    · rw [fork_pathVerts_fresh hT hlV hℓ, Finset.sum_insert]
      · rw [fork_len_fresh hℓ, fork_mass_fresh hT hlV _ hℓ, Finset.sum_congr rfl hpathT]
        unfold forkY; rw [if_pos (mem_forkLabels.1 hℓ)]
      · intro h; exact not_fresh_of_mem (mem_pathVerts.1 h).1 (mem_forkLabels.1 hℓ)
theorem forkSplit_fresh {x : ℕ → ℕ} {i : ℕ} :
    T.forkSplit l m x (T.fresh + i) = if i < m then x l / m + (if i < x l % m then 1 else 0)
      else (if T.fresh + i = l then 0 else x (T.fresh + i)) := by
  unfold WTree.forkSplit
  by_cases hi : i < m
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hi, show T.fresh + i - T.fresh = i by omega]
  · rw [if_neg (by omega), if_neg hi]
theorem forkSplit_fresh_bounds {x : ℕ → ℕ} (hmx : m + 1 ≤ x l) (hm : 1 ≤ m) {w : ℕ}
    (hw : w ∈ T.forkLabels m) :
    1 ≤ T.forkSplit l m x w ∧ T.forkSplit l m x w * m + 1 ≤ x l + m := by
  have hwf := mem_forkLabels.1 hw
  unfold WTree.forkSplit; rw [if_pos hwf]
  have h1 := Nat.div_add_mod (x l) m
  have h2 := Nat.mod_lt (x l) (by omega : m > 0)
  have h3 : 1 ≤ x l / m := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have h4 : (x l / m + 1) * m = m * (x l / m) + m := by ring
  have h5 : (x l / m + 0) * m = m * (x l / m) := by ring
  split_ifs with h
  · constructor
    · omega
    · rw [h4]; omega
  · constructor
    · omega
    · rw [h5]; omega
theorem sum_range_ite_lt (r m : ℕ) (h : r ≤ m) :
    ∑ i ∈ Finset.range m, (if i < r then 1 else 0) = r := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun i => i < r) = Finset.range r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]
theorem forkSplit_isInt (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 2 ≤ m) {x : ℕ → ℕ}
    (hmx : m + 1 ≤ x l) (hx : T.IsIntConfig k x) (δ : ℝ) :
    (T.fork l m δ).IsIntConfig k (T.forkSplit l m x) := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_fork_leaves hT hl hm1] at hw
    unfold WTree.forkSplit
    rw [if_neg (fun h => hw (Or.inr (mem_forkLabels.2 h)))]
    split_ifs with h
    · rfl
    · exact hx.1 w (fun h' => hw (Or.inl ⟨h', h⟩))
  · intro ℓ hℓ
    rw [mem_fork_leaves hT hl hm1] at hℓ
    rcases hℓ with ⟨hℓ, hne⟩ | hℓ
    · unfold WTree.forkSplit
      rw [if_neg (not_fresh_of_mem (leaves_subset hℓ)), if_neg hne]; exact hx.2.1 ℓ hℓ
    · exact (forkSplit_fresh_bounds hmx hm1 hℓ).1
  · rw [fork_leaves hT hl hm1, Finset.sum_union]
    · have e1 : ∑ w ∈ T.leaves.erase l, T.forkSplit l m x w = ∑ w ∈ T.leaves.erase l, x w :=
        Finset.sum_congr rfl (fun w hw => by
          rw [Finset.mem_erase] at hw; unfold WTree.forkSplit
          rw [if_neg (not_fresh_of_mem (leaves_subset hw.2)), if_neg hw.1])
      have e2 : ∑ w ∈ T.forkLabels m, T.forkSplit l m x w = x l := by
        rw [sum_forkLabels_nat]
        rw [Finset.sum_congr rfl (g := fun i => x l / m + (if i < x l % m then 1 else 0))]
        · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            sum_range_ite_lt _ _ (Nat.mod_lt _ (by omega)).le]
          exact Nat.div_add_mod (x l) m
        · intro i hi; rw [Finset.mem_range] at hi; rw [forkSplit_fresh, if_pos hi]
      rw [e1, e2, Finset.sum_erase_add _ _ hl]; exact hx.2.2
    · rw [Finset.disjoint_left]
      intro w hw hw'
      exact not_fresh_of_mem (leaves_subset (Finset.mem_of_mem_erase hw)) (mem_forkLabels.1 hw')
theorem frac_root_leaf (hT : T.IsGameTree) (hrl : T.root ∈ T.leaves) {z : ℕ → ℝ}
    (hz : T.IsFracConfig k z) : z T.root = k := by
  have : T.leaves = {T.root} := by
    ext ℓ; constructor
    · intro h; rw [Finset.mem_singleton]; exact root_leaf_only hT hrl (leaves_subset h)
    · intro h; rw [Finset.mem_singleton] at h; rw [h]; exact hrl
  have hs := hz.2.2; rw [this, Finset.sum_singleton] at hs; exact hs
theorem forkLength_mem {x : ℕ → ℕ} (hne : (T.admissibleForkLengths k l m x).Nonempty) :
    T.forkLength k l m x ∈ T.admissibleForkLengths k l m x := by
  unfold WTree.forkLength; rw [if_pos hne]
  set A := T.admissibleForkLengths k l m x with hA
  have hbdd : BddAbove A := ⟨1, fun δ hδ => hδ.2.1⟩
  obtain ⟨δ0, hδ0⟩ := hne
  have hS : δ0 ≤ sSup A := le_csSup hbdd hδ0
  have hpos : 0 < sSup A := lt_of_lt_of_le hδ0.1 hS
  obtain ⟨δ', hδ', hlt⟩ := exists_lt_of_lt_csSup ⟨δ0, hδ0⟩ (show sSup A / 2 < sSup A by linarith)
  refine ⟨by linarith, by linarith [hδ'.2.1], ?_⟩
  intro s hs
  exact hδ'.2.2 s ⟨hs.1, by linarith [hs.2]⟩
theorem fork_admissible (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hm : 2 ≤ m)
    {x : ℕ → ℕ} (hmx : m + 1 ≤ x l) (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) :
    (T.admissibleForkLengths k l m x).Nonempty := by
  have hm1 : 1 ≤ m := by omega
  have hlV := leaves_subset hl
  have hmpos : (0 : ℝ) < m := by positivity
  set c := (m : ℝ) ^ (-eps k) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos hmpos _
  set Zf : ℝ → ℝ := fun s => (T.setLen l (T.len l + s * c)).fracMin k l with hZf
  have hZf0 : Zf 0 = T.fracMin k l := by
    simp only [hZf, zero_mul, add_zero, setLen_self]
  have hcont : ContinuousAt Zf 0 := by
    by_cases hlr : l = T.root
    · have : ∀ s, Zf s = T.fracMin k l := by
        intro s
        simp only [hZf]
        subst hlr
        have hTs : (T.setLen T.root (T.len T.root + s * c)).IsGameTree :=
          isGameTree_setLen hT (fun _ h => absurd rfl h)
        rw [frac_root_leaf hT hl (fracMin_isFrac hk hT)]
        exact frac_root_leaf hTs hl (fracMin_isFrac hk hTs)
      rw [show Zf = fun _ => T.fracMin k l from funext this]
      exact continuousAt_const
    · have h1 := (elong_mono hk hT hl hlr).2.2 l 0 (le_refl 0)
      have h2 : ContinuousAt (fun s : ℝ => s * c) 0 := (continuous_id.mul continuous_const).continuousAt
      have h3 : ContinuousAt (fun u : ℝ => (T.elongAt l u).fracMin k l) ((fun s : ℝ => s * c) 0) := by
        simpa using h1
      exact ContinuousAt.comp (g := fun u : ℝ => (T.elongAt l u).fracMin k l) h3 h2
  obtain ⟨hy, -, hxy⟩ := hI l hl
  have hxl : ((m : ℝ) + 1) ≤ (x l : ℝ) := by exact_mod_cast hmx
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set θ := max ((m : ℝ) / 2) ((x l : ℝ) - 1 - (m : ℝ) / 2) with hθ
  have hθy : θ < Zf 0 := by
    rw [hZf0]; apply max_lt <;> linarith
  have hev := hcont.eventually (lt_mem_nhds hθy)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ0, hδ0, hball⟩ := hev
  refine ⟨min (δ0 / 2) 1, by positivity, min_le_right _ _, ?_⟩
  intro s hs
  have hs0 : 0 < s := hs.1
  have hsδ : s < δ0 := by
    have := hs.2; have := min_le_left (δ0 / 2) 1; linarith
  have hZs : θ < Zf s := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ)
  have hθ1 : (m : ℝ) / 2 < Zf s := lt_of_le_of_lt (le_max_left _ _) hZs
  have hθ2 : (x l : ℝ) - 1 - (m : ℝ) / 2 < Zf s := lt_of_le_of_lt (le_max_right _ _) hZs
  rw [fork_fracMin hk hT hl hm hs0]
  intro ℓ hℓ
  rw [mem_fork_leaves hT hl hm1] at hℓ
  rcases hℓ with ⟨hℓ, hne⟩ | hℓ
  · have hlr : l ≠ T.root := by
      intro h; rw [h] at hl hne
      exact hne (root_leaf_only hT hl (leaves_subset hℓ))
    have hfy : forkY T l m ((T.setLen l (T.len l + s * c)).fracMin k) ℓ =
        (T.elongAt l (s * c)).fracMin k ℓ := by
      unfold forkY; rw [if_neg (not_fresh_of_mem (leaves_subset hℓ)), if_neg hne]; rfl
    have hfx : T.forkSplit l m x ℓ = x ℓ := by
      unfold WTree.forkSplit; rw [if_neg (not_fresh_of_mem (leaves_subset hℓ)), if_neg hne]
    rw [hfy, hfx]
    have hmono := (elong_mono hk hT hl hlr).1 0 (s * c) (le_refl 0) (by positivity) ℓ hℓ hne
    rw [elongAt_zero] at hmono
    obtain ⟨a1, a2, a3⟩ := hI ℓ hℓ
    exact ⟨by linarith, a2, by linarith⟩
  · have hfy : forkY T l m ((T.setLen l (T.len l + s * c)).fracMin k) ℓ = Zf s / m := by
      unfold forkY; rw [if_pos (mem_forkLabels.1 hℓ)]
    rw [hfy]
    obtain ⟨b1, b2⟩ := forkSplit_fresh_bounds (T := T) hmx hm1 hℓ
    have b2' : ((T.forkSplit l m x ℓ : ℕ) : ℝ) * m + 1 ≤ (x l : ℝ) + m := by exact_mod_cast b2
    refine ⟨?_, b1, ?_⟩
    · rw [le_div_iff₀ hmpos]; linarith
    · rw [div_add' _ _ _ hmpos.ne', lt_div_iff₀ hmpos]; nlinarith
end Fork
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section RepCost
variable {T : WTree} {k : ℕ}
noncomputable def potR (T : WTree) (y : ℕ → ℝ) (x : ℕ → ℕ) : ℝ :=
  8 * ∑ u ∈ T.V.erase T.root, T.len u * max (T.mass (WTree.toReal x) u - T.mass y u - 1 / 2) 0
theorem potR_nonneg (hT : T.IsGameTree) (y : ℕ → ℝ) (x : ℕ → ℕ) : 0 ≤ potR T y x := by
  unfold potR
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro u hu
  rw [Finset.mem_erase] at hu
  exact mul_nonneg (len_pos hT hu.2 hu.1).le (le_max_right _ _)
theorem OT_nonneg (hT : T.IsGameTree) (y y' : ℕ → ℝ) : 0 ≤ T.OT y y' := by
  unfold WTree.OT
  apply Finset.sum_nonneg; intro u hu
  rw [Finset.mem_erase] at hu
  exact mul_nonneg (len_pos hT hu.2 hu.1).le (abs_nonneg _)
theorem rc_eps_pos (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
theorem rc_two_k_rpow (hk : 2 ≤ k) : (2 * (k : ℝ)) ^ eps k = 4 / 3 := by
  unfold eps
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) < 2 * k := by linarith
  rw [Real.rpow_def_of_pos (by linarith)]
  have hne : Real.log (2 * (k : ℝ)) ≠ 0 := (Real.log_pos h1).ne'
  rw [show Real.log (2 * (k : ℝ)) * (Real.log (4 / 3) / Real.log (2 * k)) = Real.log (4 / 3) by
    field_simp]
  exact Real.exp_log (by norm_num)
theorem pathVerts_sub (hT : T.IsGameTree) {a v : ℕ} (hv : v ∈ T.V) :
    T.pathVerts a v ⊆ T.V.erase T.root := by
  intro w hw
  rw [mem_pathVerts] at hw
  obtain ⟨hwV, _, hwv, hne⟩ := hw
  refine Finset.mem_erase.2 ⟨fun h => hne ?_, hwV⟩
  subst h
  exact desc_antisymm hT (root_mem hT) hwv (desc_root hT hv)
theorem dist_ratio (hk : 2 ≤ k) (hT : T.IsGameTree)
    (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ)
    {v ℓ ℓ' : ℕ} (hv : v ∈ T.V) (hℓ : ℓ ∈ T.leaves) (hℓv : T.Desc ℓ v) (hℓ' : ℓ' ∈ T.leaves)
    (hℓ'v : T.Desc ℓ' v) : T.dist ℓ' v ≤ 4 / 3 * T.dist ℓ v := by
  have hfrac := fracMin_isFrac hk hT
  have hnn : ∀ w, 0 ≤ T.fracMin k w := hfrac.2.1
  have hε := rc_eps_pos hk
  have hFO := (Aux.fracMin_static k hk T hT).2.2.2.1
  have hur := desc_root hT hv
  set F : ℕ → ℝ := fun w => T.len w * (T.mass (T.fracMin k) w) ^ eps k with hF
  have split : ∀ a, a ∈ T.leaves → T.Desc a v →
      ∑ w ∈ T.pathVerts a T.root, F w =
        ∑ w ∈ T.pathVerts a v, F w + ∑ w ∈ T.pathVerts v T.root, F w := by
    intro a ha hav
    obtain ⟨he, hd⟩ := pathVerts_split hT (leaves_subset ha) hav hur
    rw [he, Finset.sum_union hd]
  have heq : ∑ w ∈ T.pathVerts ℓ v, F w = ∑ w ∈ T.pathVerts ℓ' v, F w := by
    have e1 := split ℓ hℓ hℓv
    have e2 := split ℓ' hℓ' hℓ'v
    have f1 := hFO ℓ hℓ
    have f2 := hFO ℓ' hℓ'
    simp only [hF] at e1 e2
    linarith
  have hroot : T.mass (T.fracMin k) T.root = k := mass_root_frac hT hfrac
  have lo : (1 / 2 : ℝ) ^ eps k * T.dist ℓ' v ≤ ∑ w ∈ T.pathVerts ℓ' v, F w := by
    unfold WTree.dist; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w hw
    have hw' := Finset.mem_erase.1 (pathVerts_sub hT hv hw)
    have hlen := (len_pos hT hw'.2 hw'.1).le
    have hm : (1 / 2 : ℝ) ≤ T.mass (T.fracMin k) w :=
      (hy ℓ' hℓ').trans (le_mass hnn (leaves_subset hℓ') (mem_pathVerts.1 hw).2.1)
    have := Real.rpow_le_rpow (by norm_num) hm hε.le
    simp only [hF]
    nlinarith
  have hi : ∑ w ∈ T.pathVerts ℓ v, F w ≤ (k : ℝ) ^ eps k * T.dist ℓ v := by
    unfold WTree.dist; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w hw
    have hw' := Finset.mem_erase.1 (pathVerts_sub hT hv hw)
    have hlen := (len_pos hT hw'.2 hw'.1).le
    have hm : T.mass (T.fracMin k) w ≤ k := hroot ▸ mass_le_root hT hnn w
    have := Real.rpow_le_rpow (mass_nonneg hnn w) hm hε.le
    simp only [hF]
    nlinarith
  have hk' : (k : ℝ) ^ eps k = (1 / 2 : ℝ) ^ eps k * (4 / 3) := by
    rw [← rc_two_k_rpow hk, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ eps k := Real.rpow_pos_of_pos (by norm_num) _
  have : (1 / 2 : ℝ) ^ eps k * T.dist ℓ' v ≤ (1 / 2 : ℝ) ^ eps k * (4 / 3 * T.dist ℓ v) := by
    rw [hk'] at hi; rw [heq] at hi; nlinarith
  exact le_of_mul_le_mul_left this hpos
theorem mass_moveOne (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (hxa : 1 ≤ x a) (u : ℕ) :
    T.mass (WTree.toReal (WTree.moveOne x a b)) u = T.mass (WTree.toReal x) u
      - (if a ∈ T.V ∧ T.Desc a u then 1 else 0) + (if b ∈ T.V ∧ T.Desc b u then 1 else 0) := by
  have hpt : ∀ v, WTree.toReal (WTree.moveOne x a b) v =
      WTree.toReal x v - (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    intro v; rw [toReal_apply, toReal_apply, moveOne_apply x hab]
    by_cases hvb : v = b
    · subst hvb; rw [if_pos rfl, if_neg (Ne.symm hab), if_pos rfl]; push_cast; ring
    · by_cases hva : v = a
      · subst hva; rw [if_neg hvb, if_pos rfl, if_pos rfl, if_neg hvb]
        push_cast [Nat.cast_sub hxa]; ring
      · rw [if_neg hvb, if_neg hva, if_neg hva, if_neg hvb]; ring
  unfold WTree.mass
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter]
theorem move_cost (hk : 2 ≤ k) (hT : T.IsGameTree)
    (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ)
    {x : ℕ → ℕ} {ℓ ℓ' v : ℕ} (hℓL : ℓ ∈ T.leaves) (hxℓ : 1 ≤ x ℓ) (hℓ' : ℓ' ∈ T.leaves)
    (hne : ℓ ≠ ℓ') (hv : v ∈ T.V) (hℓv : T.Desc ℓ v) (hℓ'v : T.Desc ℓ' v)
    (hA : ∀ u ∈ T.pathVerts ℓ v, (3 / 2 : ℝ) ≤ T.mass (WTree.toReal x) u - T.mass (T.fracMin k) u)
    (hB : ∀ u ∈ T.pathVerts ℓ' v, T.mass (WTree.toReal x) u < T.mass (T.fracMin k) u) :
    T.OT (WTree.toReal x) (WTree.toReal (WTree.moveOne x ℓ ℓ')) +
      potR T (T.fracMin k) (WTree.moveOne x ℓ ℓ') ≤ potR T (T.fracMin k) x := by
  set y := T.fracMin k with hydef
  set A := T.pathVerts ℓ v with hAdef
  set B := T.pathVerts ℓ' v with hBdef
  set x' := WTree.moveOne x ℓ ℓ' with hx'def
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun u h1 h2 => by
    have := hA u h1; have := hB u h2; linarith
  have hℓV := leaves_subset hℓL
  have hℓ'V := leaves_subset hℓ'
  have hpt : ∀ u ∈ T.V.erase T.root,
      T.len u * |T.mass (WTree.toReal x) u - T.mass (WTree.toReal x') u|
        + 8 * (T.len u * max (T.mass (WTree.toReal x') u - T.mass y u - 1 / 2) 0)
        - 8 * (T.len u * max (T.mass (WTree.toReal x) u - T.mass y u - 1 / 2) 0)
      ≤ (if u ∈ B then 5 * T.len u else 0) - (if u ∈ A then 7 * T.len u else 0) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    have hlen := (len_pos hT hu.2 hu.1).le
    rw [hx'def, mass_moveOne x hne hxℓ u]
    set m := T.mass (WTree.toReal x) u
    set c := T.mass y u
    by_cases huA : u ∈ A
    · have h1 : (3 / 2 : ℝ) ≤ m - c := hA u huA
      have hℓu : T.Desc ℓ u := (mem_pathVerts.1 huA).2.1
      have huB : u ∉ B := fun h => Finset.disjoint_left.1 hAB huA h
      have hnot : ¬ T.Desc ℓ' u := by
        intro h
        exact huB (mem_pathVerts.2 ⟨hu.2, h, (mem_pathVerts.1 huA).2.2.1,
          (mem_pathVerts.1 huA).2.2.2⟩)
      rw [if_pos ⟨hℓV, hℓu⟩, if_neg (fun h => hnot h.2), if_pos huA, if_neg huB]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      rw [show m - (m - 1 + 0) = 1 by ring, abs_one]
      nlinarith
    · by_cases huB : u ∈ B
      · have h1 : m < c := hB u huB
        have hℓ'u : T.Desc ℓ' u := (mem_pathVerts.1 huB).2.1
        have hnot : ¬ T.Desc ℓ u := by
          intro h
          exact huA (mem_pathVerts.2 ⟨hu.2, h, (mem_pathVerts.1 huB).2.2.1,
            (mem_pathVerts.1 huB).2.2.2⟩)
        rw [if_neg (fun h => hnot h.2), if_pos ⟨hℓ'V, hℓ'u⟩, if_pos huB, if_neg huA]
        rw [max_eq_right (a := m - c - 1 / 2) (b := (0:ℝ)) (by linarith)]
        rw [show m - (m - 0 + 1) = -1 by ring, abs_neg, abs_one]
        have : max (m - 0 + 1 - c - 1 / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left this hlen]
      · have key : ∀ a, T.Desc a v → T.Desc a u → u ∉ T.pathVerts a v → T.Desc v u := by
          intro a hav hau hnot
          rcases desc_chain hau hav with h | h
          · by_cases huv : u = v
            · subst huv; exact desc_refl _
            · exact absurd (mem_pathVerts.2 ⟨hu.2, hau, h, huv⟩) hnot
          · exact h
        have e : T.Desc ℓ u ↔ T.Desc ℓ' u :=
          ⟨fun h => desc_trans hℓ'v (key ℓ hℓv h huA),
            fun h => desc_trans hℓv (key ℓ' hℓ'v h huB)⟩
        rw [if_neg huA, if_neg huB]
        by_cases h : T.Desc ℓ u
        · rw [if_pos ⟨hℓV, h⟩, if_pos ⟨hℓ'V, e.1 h⟩]
          rw [show m - 1 + 1 = m by ring, sub_self, abs_zero]; linarith
        · rw [if_neg (fun hh => h hh.2), if_neg (fun hh => h (e.2 hh.2))]
          rw [show m - 0 + 0 = m by ring, sub_self, abs_zero]; linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib (f := fun u => if u ∈ B then 5 * T.len u else 0),
    Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (pathVerts_sub hT hv), Finset.inter_eq_right.2 (pathVerts_sub hT hv),
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hr := dist_ratio hk hT hy hv hℓL hℓv hℓ' hℓ'v
  have hd0 : 0 ≤ T.dist ℓ v := by
    unfold WTree.dist
    exact Finset.sum_nonneg fun w hw => by
      have hw' := Finset.mem_erase.1 (pathVerts_sub hT hv hw)
      exact (len_pos hT hw'.2 hw'.1).le
  unfold WTree.OT potR
  unfold WTree.dist at hr hd0
  linarith
theorem transferCost_append (x : ℕ → ℕ) (zs : List (ℕ → ℕ)) (z : ℕ → ℕ) :
    T.transferCost x (zs ++ [z]) = T.transferCost x zs +
      ENNReal.ofReal (T.OT (WTree.toReal (responseEnd x zs)) (WTree.toReal z)) := by
  induction zs generalizing x with
  | nil => simp [WTree.transferCost, responseEnd_nil]
  | cons a zs ih =>
    simp only [List.cons_append, WTree.transferCost, ih, responseEnd_cons]
    rw [add_assoc]
theorem trace_cost (hk : 2 ≤ k) (hT : T.IsGameTree)
    (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) {x : ℕ → ℕ} (hx : T.IsIntConfig k x) :
    ∀ n zs, T.repairTrace (T.fracMin k) x n = some zs →
      T.transferCost x zs + ENNReal.ofReal (potR T (T.fracMin k) (responseEnd x zs)) ≤
        ENNReal.ofReal (potR T (T.fracMin k) x) := by
  have hfrac := fracMin_isFrac hk hT
  intro n
  induction n with
  | zero =>
    intro zs h
    simp only [WTree.repairTrace, Option.some.injEq] at h
    subst h; simp [WTree.transferCost, responseEnd_nil]
  | succ n ih =>
    intro zs h
    rcases h0 : T.repairTrace (T.fracMin k) x n with _ | zs0
    · simp [WTree.repairTrace, h0] at h
    rcases h1 : T.repairStep (T.fracMin k) (responseEnd x zs0) with _ | z
    · simp [WTree.repairTrace, h0, h1] at h
    have hzs : zs = zs0 ++ [z] := by
      simp [WTree.repairTrace, h0, h1] at h; exact h.symm
    subst hzs
    obtain ⟨zs0, h', he, -, -⟩ := repair_trace_inv hT hfrac hx n
    rw [h0, Option.some.injEq] at h'
    subst h'
    have ih' := ih zs0 h0
    rw [transferCost_append, responseEnd_append]
    set e := responseEnd x zs0
    have hstepR : T.OT (WTree.toReal e) (WTree.toReal z) + potR T (T.fracMin k) z ≤
        potR T (T.fracMin k) e := by
      by_cases hs : T.overloadedLeaves (T.fracMin k) e = ∅
      · rw [repairStep_stable hs, Option.some.injEq] at h1
        subst h1
        have : T.OT (WTree.toReal e) (WTree.toReal e) = 0 := by unfold WTree.OT; simp
        rw [this, zero_add]
      · have hne : (T.overloadedLeaves (T.fracMin k) e).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 hs
        obtain ⟨ℓ, ℓ', v, hℓ, hℓ', -, hneq, hv, hℓv, hℓ'v, hA, hB, hstep⟩ :=
          repairStep_move hT hfrac he hne
        rw [hstep, Option.some.injEq] at h1
        subst h1
        have h2 := two_le_of_overloaded hfrac.2.1 hℓ
        exact move_cost hk hT hy (mem_overloaded.1 hℓ).1 (by omega) hℓ' hneq hv hℓv hℓ'v hA hB
    calc T.transferCost x zs0 + ENNReal.ofReal (T.OT (WTree.toReal e) (WTree.toReal z)) +
          ENNReal.ofReal (potR T (T.fracMin k) z)
        = T.transferCost x zs0 + (ENNReal.ofReal (T.OT (WTree.toReal e) (WTree.toReal z)) +
          ENNReal.ofReal (potR T (T.fracMin k) z)) := by rw [add_assoc]
      _ ≤ T.transferCost x zs0 + ENNReal.ofReal (potR T (T.fracMin k) e) := by
          gcongr
          rw [← ENNReal.ofReal_add (OT_nonneg hT _ _) (potR_nonneg hT _ _)]
          exact ENNReal.ofReal_le_ofReal hstepR
      _ ≤ _ := ih'
theorem repair_cost_proof (hk : 2 ≤ k) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.transferCost x (T.repairMoves (T.fracMin k) x) +
        ENNReal.ofReal (potR T (T.fracMin k) (T.repairAll (T.fracMin k) x)) ≤
      ENNReal.ofReal (potR T (T.fracMin k) x) := by
  obtain ⟨n, hn, -⟩ := repair_spec hT (fracMin_isFrac hk hT) hx
  exact trace_cost hk hT hy hx n _ hn
end RepCost
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section ForkCost
variable {T : WTree} {k : ℕ} {l m : ℕ}
theorem forkSplit_sum (hm : 1 ≤ m) (x : ℕ → ℕ) :
    ∑ w ∈ T.forkLabels m, T.forkSplit l m x w = x l := by
  rw [sum_forkLabels_nat]
  rw [Finset.sum_congr rfl (g := fun i => x l / m + (if i < x l % m then 1 else 0))]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      sum_range_ite_lt _ _ (Nat.mod_lt _ (by omega)).le]
    exact Nat.div_add_mod (x l) m
  · intro i hi; rw [Finset.mem_range] at hi; rw [forkSplit_fresh, if_pos hi]
theorem fc_mass_zero (hT : T.IsGameTree) (hl : l ∈ T.V) {z : ℕ → ℝ}
    (hz : ∀ w ∈ T.forkLabels m, z w = 0) {δ : ℝ} {u : ℕ} (hu : u ∈ T.V) :
    (T.fork l m δ).mass z u = T.mass z u := by
  rw [fork_mass_of_mem hT hl _ hu, Finset.sum_eq_zero hz]; simp
theorem fc_mass_split (hT : T.IsGameTree) (hl : l ∈ T.V) (hm : 1 ≤ m) (x : ℕ → ℕ) {δ : ℝ}
    {u : ℕ} (hu : u ∈ T.V) :
    (T.fork l m δ).mass (WTree.toReal (T.forkSplit l m x)) u = T.mass (WTree.toReal x) u := by
  rw [fork_mass_of_mem hT hl _ hu]
  have h1 : T.mass (WTree.toReal (T.forkSplit l m x)) u =
      T.mass (WTree.toReal x) u - if T.Desc l u then (x l : ℝ) else 0 := by
    unfold WTree.mass
    rw [Finset.sum_congr rfl (g := fun v => WTree.toReal x v - if v = l then (x l : ℝ) else 0)]
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      congr 1
      simp only [Finset.mem_filter, hl, true_and]
    · intro v hv
      simp only [Finset.mem_filter] at hv
      rw [toReal_apply, toReal_apply]
      unfold WTree.forkSplit
      rw [if_neg (not_fresh_of_mem hv.1)]
      split_ifs with h
      · subst h; simp
      · ring
  have h2 : ∑ w ∈ T.forkLabels m, WTree.toReal (T.forkSplit l m x) w = (x l : ℝ) := by
    simp only [toReal_apply]
    exact_mod_cast forkSplit_sum hm x
  rw [h1, h2]; split_ifs <;> ring
theorem max_sub_le (a b b' : ℝ) : max (a - b' - 1 / 2) 0 ≤ max (a - b - 1 / 2) 0 + |b - b'| := by
  rcases le_total 0 (a - b' - 1 / 2) with h | h
  · rw [max_eq_left h]
    have := le_max_left (a - b - 1 / 2) 0
    have := le_abs_self (b - b')
    linarith
  · rw [max_eq_right h]
    exact add_nonneg (le_max_right _ _) (abs_nonneg _)
theorem fork_cost_real (hk : 2 ≤ k) (hT : T.IsGameTree) {x : ℕ → ℕ} (hx : T.IsIntConfig k x)
    (hl : l ∈ T.leaves) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hI' : (T.fork l m δ).InvI (T.forkSplit l m x) ((T.fork l m δ).fracMin k)) :
    (T.fork l m δ).OT (WTree.toReal x) (WTree.toReal (T.forkSplit l m x)) +
      8 * ∑ u ∈ (T.fork l m δ).V.erase (T.fork l m δ).root, (T.fork l m δ).len u *
        max ((T.fork l m δ).mass (WTree.toReal (T.forkSplit l m x)) u -
          (T.fork l m δ).mass ((T.fork l m δ).fracMin k) u - 1 / 2) 0 ≤
    128 * (T.fork l m δ).OT (T.fracMin k) ((T.fork l m δ).fracMin k) +
      8 * ∑ u ∈ T.V.erase T.root, T.len u *
        max (T.mass (WTree.toReal x) u - T.mass (T.fracMin k) u - 1 / 2) 0 := by
  have hm1 : 1 ≤ m := by omega
  have hlV := leaves_subset hl
  set T' := T.fork l m δ with hT'def
  set x' := T.forkSplit l m x with hx'def
  set y := T.fracMin k with hydef
  set y' := T'.fracMin k with hy'def
  have hT' : T'.IsGameTree := isGameTree_fork hT hl hm hδ
  have hfrac := fracMin_isFrac hk hT
  have hfrac' := fracMin_isFrac hk hT'
  have hFr : ∀ w ∈ T.forkLabels m, w ∉ T.V := fun w hw hwV =>
    not_fresh_of_mem hwV (mem_forkLabels.1 hw)
  have hxF : ∀ w ∈ T.forkLabels m, WTree.toReal x w = 0 := fun w hw => by
    rw [toReal_apply, hx.1 w (fun h => hFr w hw (leaves_subset h))]; simp
  have hyF : ∀ w ∈ T.forkLabels m, y w = 0 := fun w hw =>
    hfrac.1 w (fun h => hFr w hw (leaves_subset h))
  have hrF : T.root ∉ T.forkLabels m := fun h => hFr _ h (root_mem hT)
  have hsplitV : T'.V.erase T'.root = T.V.erase T.root ∪ T.forkLabels m := by
    rw [fork_V, fork_root, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hrF]
  have hdisj : Disjoint (T.V.erase T.root) (T.forkLabels m) :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) forkLabels_disj
  set a : ℕ → ℝ := fun u => T'.len u *
    |T'.mass (WTree.toReal x) u - T'.mass (WTree.toReal x') u| with ha
  set b' : ℕ → ℝ := fun u => T'.len u *
    max (T'.mass (WTree.toReal x') u - T'.mass y' u - 1 / 2) 0 with hb'
  set c : ℕ → ℝ := fun u => T'.len u * |T'.mass y u - T'.mass y' u| with hc
  set b : ℕ → ℝ := fun u => T.len u * max (T.mass (WTree.toReal x) u - T.mass y u - 1 / 2) 0
    with hb
  have hold : ∀ u ∈ T.V.erase T.root, a u + 8 * b' u ≤ 128 * c u + 8 * b u := by
    intro u hu
    rw [Finset.mem_erase] at hu
    have hlen := (len_pos hT hu.2 hu.1).le
    simp only [ha, hb', hc, hb]
    rw [fork_len_of_mem hu.2, fc_mass_zero hT hlV hxF hu.2, fc_mass_split hT hlV hm1 x hu.2,
      fc_mass_zero hT hlV hyF hu.2, sub_self, abs_zero, mul_zero, zero_add]
    have h1 := max_sub_le (T.mass (WTree.toReal x) u) (T.mass y u) (T'.mass y' u)
    have h2 := mul_le_mul_of_nonneg_left h1 hlen
    have h3 : 0 ≤ T.len u * |T.mass y u - T'.mass y' u| := mul_nonneg hlen (abs_nonneg _)
    nlinarith
  have hnew : ∀ w ∈ T.forkLabels m, a w + 8 * b' w ≤ 128 * c w := by
    intro w hw
    have hwL : w ∈ T'.leaves := (mem_fork_leaves hT hl hm1).2 (Or.inr hw)
    obtain ⟨hy1, -, hx1⟩ := hI' w hwL
    simp only [ha, hb', hc]
    rw [fork_len_fresh hw, fork_mass_fresh hT hlV _ hw, fork_mass_fresh hT hlV _ hw,
      fork_mass_fresh hT hlV _ hw, fork_mass_fresh hT hlV _ hw, hxF w hw, hyF w hw]
    simp only [toReal_apply]
    have hx0 : (0 : ℝ) ≤ (x' w : ℝ) := Nat.cast_nonneg _
    rw [zero_sub, abs_neg, abs_of_nonneg hx0, zero_sub, abs_neg,
      abs_of_nonneg (hfrac'.2.1 w)]
    have hmx : max ((x' w : ℝ) - y' w - 1 / 2) 0 ≤ 2 * y' w :=
      max_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hmx hδ.le
    nlinarith
  have hc0 : ∀ u ∈ T.V.erase T.root, 0 ≤ c u := fun u hu => by
    rw [Finset.mem_erase] at hu
    simp only [hc]; rw [fork_len_of_mem hu.2]
    exact mul_nonneg (len_pos hT hu.2 hu.1).le (abs_nonneg _)
  have hOTx : T'.OT (WTree.toReal x) (WTree.toReal x') =
      ∑ u ∈ T.V.erase T.root, a u + ∑ u ∈ T.forkLabels m, a u := by
    unfold WTree.OT; rw [hsplitV, Finset.sum_union hdisj]
  have hOTy : T'.OT y y' = ∑ u ∈ T.V.erase T.root, c u + ∑ u ∈ T.forkLabels m, c u := by
    unfold WTree.OT; rw [hsplitV, Finset.sum_union hdisj]
  have hP' : ∑ u ∈ T'.V.erase T'.root, b' u =
      ∑ u ∈ T.V.erase T.root, b' u + ∑ u ∈ T.forkLabels m, b' u := by
    rw [hsplitV, Finset.sum_union hdisj]
  have s1 := Finset.sum_le_sum hold
  have s2 := Finset.sum_le_sum hnew
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at s1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s2
  show T'.OT (WTree.toReal x) (WTree.toReal x') + 8 * ∑ u ∈ T'.V.erase T'.root, b' u ≤
    128 * T'.OT y y' + 8 * ∑ u ∈ T.V.erase T.root, b u
  rw [hOTx, hOTy, hP']
  linarith
theorem fork_step_proof (hk : 2 ≤ k) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (hl : l ∈ T.leaves)
    (h3 : 3 ≤ x l) (hm : 2 ≤ m) (hmx : m ≤ x l - 1) :
    (T.fork l m (T.forkLength k l m x)).transferCost x [T.forkSplit l m x] +
        ENNReal.ofReal (8 * ∑ u ∈ (T.fork l m (T.forkLength k l m x)).V.erase (T.fork l m (T.forkLength k l m x)).root, (T.fork l m (T.forkLength k l m x)).len u *
          max ((T.fork l m (T.forkLength k l m x)).mass (WTree.toReal (T.forkSplit l m x)) u - (T.fork l m (T.forkLength k l m x)).mass ((T.fork l m (T.forkLength k l m x)).fracMin k) u - 1 / 2) 0) ≤
      128 * ENNReal.ofReal ((T.fork l m (T.forkLength k l m x)).OT (T.fracMin k)
          ((T.fork l m (T.forkLength k l m x)).fracMin k)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by
  have hmx' : m + 1 ≤ x l := by omega
  have hne := fork_admissible hk hT hl hm hmx' hx hI
  have hmem := forkLength_mem hne
  set δ := T.forkLength k l m x with hδdef
  obtain ⟨hδ, hδ1, hall⟩ := hmem
  have hI' := hall δ ⟨hδ, le_refl _⟩
  have hT' := isGameTree_fork hT hl hm hδ
  have hreal := fork_cost_real hk hT hx hl hm hδ hI'
  have hOT0 := OT_nonneg hT' (WTree.toReal x) (WTree.toReal (T.forkSplit l m x))
  have hOTy0 := OT_nonneg hT' (T.fracMin k) ((T.fork l m δ).fracMin k)
  have hP0 : 0 ≤ 8 * ∑ u ∈ (T.fork l m δ).V.erase (T.fork l m δ).root, (T.fork l m δ).len u *
      max ((T.fork l m δ).mass (WTree.toReal (T.forkSplit l m x)) u -
        (T.fork l m δ).mass ((T.fork l m δ).fracMin k) u - 1 / 2) 0 :=
    potR_nonneg hT' _ _
  have hP1 : 0 ≤ 8 * ∑ u ∈ T.V.erase T.root, T.len u *
      max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0 :=
    potR_nonneg hT _ _
  simp only [WTree.transferCost, add_zero]
  rw [← ENNReal.ofReal_add hOT0 hP0,
    show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) hP1]
  exact ENNReal.ofReal_le_ofReal hreal
end ForkCost
end CollectiveTreeExploration.Async.P32


open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (l m : ℕ) (hl : l ∈ T.leaves)
    (h3 : 3 ≤ x l) (hm : 2 ≤ m) (hmx : m ≤ x l - 1) :
    (T.fork l m (T.forkLength k l m x)).transferCost x [T.forkSplit l m x] +
        ENNReal.ofReal (8 * ∑ u ∈ (T.fork l m (T.forkLength k l m x)).V.erase (T.fork l m (T.forkLength k l m x)).root, (T.fork l m (T.forkLength k l m x)).len u *
          max ((T.fork l m (T.forkLength k l m x)).mass (WTree.toReal (T.forkSplit l m x)) u - (T.fork l m (T.forkLength k l m x)).mass ((T.fork l m (T.forkLength k l m x)).fracMin k) u - 1 / 2) 0) ≤
      128 * ENNReal.ofReal ((T.fork l m (T.forkLength k l m x)).OT (T.fracMin k)
          ((T.fork l m (T.forkLength k l m x)).fracMin k)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) :=
  P32.fork_step_proof hk hT x hx hI hl h3 hm hmx
