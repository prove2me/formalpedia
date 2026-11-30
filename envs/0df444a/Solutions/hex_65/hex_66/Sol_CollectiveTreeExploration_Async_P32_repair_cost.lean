-- Prove2me | solution 1 for CollectiveTreeExploration.Async.P32.repair_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:43:01.245393+00:00
-- url     : https://prove2.me/submissions/f48af08b-227b-4009-be28-29738fb50044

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


open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.transferCost x (T.repairMoves (T.fracMin k) x) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (T.repairAll (T.fracMin k) x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) ≤
      ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) :=
  P32.repair_cost_proof hk hT x hx hy
