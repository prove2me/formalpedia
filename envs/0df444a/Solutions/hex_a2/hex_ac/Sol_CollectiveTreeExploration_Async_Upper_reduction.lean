-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Upper.reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:29:07.992452+00:00
-- url     : https://prove2.me/submissions/743b4182-5200-4976-be07-adf4797493a9

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Definitions.hex_c5.hex_07.Def_CollectiveTreeExploration_Async_WeightedTree
import Definitions.hex_04.hex_49.Def_CollectiveTreeExploration_Async_TreeMining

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


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators
open Classical
noncomputable section
def lcpLen : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => if a = b then lcpLen as bs + 1 else 0
  | _, _ => 0
def rdist (p q : List ℕ) : ℕ := p.length + q.length - 2 * lcpLen p q
def tdist (T : WTree) (a b : ℕ) : ℝ :=
  ∑ u ∈ T.V.erase T.root,
    T.len u * |(if T.Desc a u then (1 : ℝ) else 0) - (if T.Desc b u then 1 else 0)|
def cnt {k : ℕ} (s : Fin k → ℕ) (v : ℕ) : ℕ := (Finset.univ.filter (fun r => s r = v)).card
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators
open Classical
theorem le_lcpLen_iff : ∀ (p q : List ℕ) (m : ℕ),
    m ≤ lcpLen p q ↔ m ≤ p.length ∧ m ≤ q.length ∧ p.take m = q.take m
  | [], q, m => by simp only [lcpLen, List.length_nil, List.take_nil]; constructor <;> intro h <;> [exact ⟨h, by omega, by simp [show m = 0 by omega]⟩; exact h.1]
  | a :: as, [], m => by simp only [lcpLen, List.length_nil, List.take_nil]; constructor <;> intro h <;> [exact ⟨by omega, h, by simp [show m = 0 by omega]⟩; exact h.2.1]
  | a :: as, b :: bs, m => by
    cases m with
    | zero => simp
    | succ m =>
      simp only [lcpLen, List.length_cons, List.take_succ_cons, List.cons.injEq]
      by_cases hab : a = b
      · subst hab; simp only [if_true, true_and]
        rw [Nat.succ_le_succ_iff, le_lcpLen_iff as bs m]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, h3⟩
      · simp [hab]
theorem lcpLen_le_left (p q : List ℕ) : lcpLen p q ≤ p.length :=
  ((le_lcpLen_iff p q _).1 le_rfl).1
theorem lcpLen_le_right (p q : List ℕ) : lcpLen p q ≤ q.length :=
  ((le_lcpLen_iff p q _).1 le_rfl).2.1
theorem lcpLen_take (p q : List ℕ) : p.take (lcpLen p q) = q.take (lcpLen p q) :=
  ((le_lcpLen_iff p q _).1 le_rfl).2.2
theorem lcpLen_comm (p q : List ℕ) : lcpLen p q = lcpLen q p := by
  apply le_antisymm
  · rw [le_lcpLen_iff]; exact ⟨lcpLen_le_right _ _, lcpLen_le_left _ _, (lcpLen_take _ _).symm⟩
  · rw [le_lcpLen_iff]; exact ⟨lcpLen_le_right _ _, lcpLen_le_left _ _, (lcpLen_take _ _).symm⟩
theorem lcpLen_min (p q r : List ℕ) : min (lcpLen p q) (lcpLen q r) ≤ lcpLen p r := by
  rw [le_lcpLen_iff]
  refine ⟨le_trans (min_le_left _ _) (lcpLen_le_left _ _),
    le_trans (min_le_right _ _) (lcpLen_le_right _ _), ?_⟩
  have h1 : p.take (min (lcpLen p q) (lcpLen q r)) = q.take (min (lcpLen p q) (lcpLen q r)) := by
    have := congrArg (List.take (min (lcpLen p q) (lcpLen q r))) (lcpLen_take p q)
    simpa [List.take_take, min_eq_left (min_le_left _ _)] using this
  have h2 : q.take (min (lcpLen p q) (lcpLen q r)) = r.take (min (lcpLen p q) (lcpLen q r)) := by
    have := congrArg (List.take (min (lcpLen p q) (lcpLen q r))) (lcpLen_take q r)
    simpa [List.take_take, min_eq_left (min_le_right _ _)] using this
  rw [h1, h2]
theorem lcpLen_of_prefix {p q : List ℕ} (h : p <+: q) : lcpLen p q = p.length := by
  apply le_antisymm (lcpLen_le_left _ _)
  rw [le_lcpLen_iff]
  refine ⟨le_rfl, h.length_le, ?_⟩
  rw [List.take_length]; exact (List.prefix_iff_eq_take.1 h)
theorem prefix_of_lcpLen {p q : List ℕ} (h : lcpLen p q = p.length) : p <+: q := by
  have := lcpLen_take p q
  rw [h, List.take_length] at this
  rw [this]; exact List.take_prefix _ _
theorem rdist_add (p q : List ℕ) : rdist p q + 2 * lcpLen p q = p.length + q.length := by
  unfold rdist; have := lcpLen_le_left p q; have := lcpLen_le_right p q; omega
theorem rdist_comm (p q : List ℕ) : rdist p q = rdist q p := by
  unfold rdist; rw [lcpLen_comm]; omega
theorem rdist_self (p : List ℕ) : rdist p p = 0 := by
  unfold rdist; rw [lcpLen_of_prefix (List.prefix_refl p)]; omega
theorem rdist_triangle (p q r : List ℕ) : rdist p r ≤ rdist p q + rdist q r := by
  have h1 := rdist_add p q; have h2 := rdist_add q r; have h3 := rdist_add p r
  have h4 := lcpLen_min p q r
  have h5 := lcpLen_le_right p q; have h6 := lcpLen_le_left q r
  rcases le_total (lcpLen p q) (lcpLen q r) with h | h
  · rw [min_eq_left h] at h4; omega
  · rw [min_eq_right h] at h4; omega
theorem rdist_of_prefix {p q : List ℕ} (h : p <+: q) : rdist p q = q.length - p.length := by
  unfold rdist; rw [lcpLen_of_prefix h]; omega
theorem rdist_eq_zero {p q : List ℕ} (h : rdist p q = 0) : p = q := by
  have h1 := rdist_add p q
  have h2 := lcpLen_le_left p q; have h3 := lcpLen_le_right p q
  have hp : lcpLen p q = p.length := by omega
  have hq : lcpLen p q = q.length := by omega
  have := lcpLen_take p q
  rw [hp, List.take_length] at this
  rw [this]; conv_rhs => rw [← List.take_length (l := q)]
  rw [← hp, hq]
theorem rdist_child_of_prefix {t a : List ℕ} (h : t <+: a) (i : ℕ) :
    rdist (a ++ [i]) t = rdist a t + 1 := by
  rw [rdist_comm, rdist_of_prefix (h.trans (List.prefix_append _ _)), rdist_comm,
    rdist_of_prefix h]
  have := h.length_le; simp; omega
theorem step_down {a t : List ℕ} (h : a <+: t) (hne : a ≠ t) :
    a ++ [t.getD a.length 0] <+: t ∧ rdist (a ++ [t.getD a.length 0]) t + 1 = rdist a t := by
  have hlt : a.length < t.length := by
    rcases lt_or_eq_of_le h.length_le with h1 | h1
    · exact h1
    · exact absurd (List.IsPrefix.eq_of_length h h1) hne
  have hpre : a ++ [t.getD a.length 0] <+: t := by
    obtain ⟨s, rfl⟩ := h
    have hs : s ≠ [] := by rintro rfl; simp at hlt
    obtain ⟨b, s', rfl⟩ := List.exists_cons_of_ne_nil hs
    refine ⟨s', ?_⟩
    simp [List.getD_eq_getElem?_getD]
  refine ⟨hpre, ?_⟩
  rw [rdist_of_prefix hpre, rdist_of_prefix h]
  simp; omega
theorem step_up {a t : List ℕ} (h : ¬ a <+: t) :
    a ≠ [] ∧ rdist a.dropLast t + 1 = rdist a t := by
  have hne : a ≠ [] := by rintro rfl; exact h (List.nil_prefix)
  refine ⟨hne, ?_⟩
  have hlt : lcpLen a t < a.length := by
    rcases lt_or_eq_of_le (lcpLen_le_left a t) with h1 | h1
    · exact h1
    · exact absurd (prefix_of_lcpLen h1) h
  have hlen : a.dropLast.length = a.length - 1 := List.length_dropLast
  have hl : lcpLen a.dropLast t = lcpLen a t := by
    apply le_antisymm
    · have := lcpLen_min a.dropLast a t
      have h2 : lcpLen a.dropLast a = a.dropLast.length :=
        lcpLen_of_prefix (List.dropLast_prefix a)
      have h3 := lcpLen_le_left a.dropLast t
      have h4 := lcpLen_min a a.dropLast t
      rw [lcpLen_comm a a.dropLast, h2] at h4
      have h5 : lcpLen a.dropLast t ≤ a.dropLast.length := h3
      rcases le_total a.dropLast.length (lcpLen a.dropLast t) with h6 | h6
      · rw [min_eq_left h6] at h4; omega
      · rw [min_eq_right h6] at h4; exact h4
    · rw [le_lcpLen_iff]
      refine ⟨by omega, lcpLen_le_right _ _, ?_⟩
      rw [← lcpLen_take a t]
      rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
  unfold rdist; rw [hl, hlen]; have := lcpLen_le_right a t; omega
namespace ExpTreeLemmas
variable (T : ExpTree)
theorem prefix_mem {a b : List ℕ} (hb : b <+: a) (ha : a ∈ T.nodes) : b ∈ T.nodes := by
  obtain ⟨s, rfl⟩ := hb
  induction s using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton s i ih => exact ih (T.parent_mem _ i (by simpa [List.append_assoc] using ha))
theorem port_mem {a : List ℕ} {i j : ℕ} (hij : j ≤ i) (h : a ++ [i] ∈ T.nodes) :
    a ++ [j] ∈ T.nodes := by
  induction i with
  | zero => have : j = 0 := by omega
            subst this; exact h
  | succ i ih =>
    rcases Nat.lt_or_ge j (i + 1) with h1 | h1
    · exact ih (by omega) (T.ports_consecutive a i h)
    · have : j = i + 1 := by omega
      subst this; exact h
theorem port_lt_card {a : List ℕ} {i : ℕ} (h : a ++ [i] ∈ T.nodes) : i < T.nodes.card := by
  have hsub : (Finset.range (i + 1)).image (fun j => a ++ [j]) ⊆ T.nodes := by
    intro b hb; simp only [Finset.mem_image, Finset.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb; exact port_mem T (by omega) h
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), Finset.card_range] at this
  omega
theorem mem_iff_lt_deg (a : List ℕ) (i : ℕ) : a ++ [i] ∈ T.nodes ↔ i < T.deg a := by
  unfold ExpTree.deg
  constructor
  · intro h
    have hsub : Finset.range (i + 1) ⊆
        (Finset.range (T.nodes.card + 1)).filter (fun i => a ++ [i] ∈ T.nodes) := by
      intro j hj; simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := port_lt_card T h; omega, port_mem T (by omega) h⟩
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  · intro h; by_contra hi
    have hsub : (Finset.range (T.nodes.card + 1)).filter (fun i => a ++ [i] ∈ T.nodes) ⊆
        Finset.range i := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      by_contra hji; exact hi (port_mem T (by omega) hj.2)
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
theorem length_le_depth {a : List ℕ} (ha : a ∈ T.nodes) : a.length ≤ T.depth :=
  Finset.le_sup (f := List.length) ha
end ExpTreeLemmas
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
noncomputable section
variable {k : ℕ} (S : CTMStrategy k)
def lastAfter (st : GState) (recs : List StepRecord) : GState :=
  match recs.getLast? with
  | some r => r.after
  | none => st
theorem lastAfter_snoc (st : GState) (recs : List StepRecord) (r : StepRecord) :
    lastAfter st (recs ++ [r]) = r.after := by
  simp [lastAfter]
theorem ctmRunFrom_snoc : ∀ (es past : List Event) (st : GState) (recs : List StepRecord)
    (e : Event) (st' : GState) (c : ℝ≥0∞),
    ctmRunFrom S past es st = some recs →
    ctmStep S (past ++ es) (lastAfter st recs) e = some (st', c) →
    ctmRunFrom S past (es ++ [e]) st = some (recs ++ [⟨lastAfter st recs, e, st', c⟩])
  | [], past, st, recs, e, st', c, h1, h2 => by
    simp only [ctmRunFrom, Option.some.injEq] at h1
    subst h1
    simp only [List.append_nil, lastAfter, List.getLast?_nil] at h2
    simp [ctmRunFrom, h2, lastAfter]
  | e0 :: es, past, st, recs, e, st', c, h1, h2 => by
    simp only [ctmRunFrom] at h1
    cases hstep : ctmStep S past st e0 with
    | none => rw [hstep] at h1; simp at h1
    | some p =>
      obtain ⟨st0, c0⟩ := p
      rw [hstep] at h1
      simp only [Option.map_eq_some_iff] at h1
      obtain ⟨recs', hrun, rfl⟩ := h1
      have hla : lastAfter st (⟨st, e0, st0, c0⟩ :: recs') = lastAfter st0 recs' := by
        cases recs' with
        | nil => simp [lastAfter]
        | cons r rs =>
          obtain ⟨a, ha⟩ : ∃ a, (r :: rs).getLast? = some a := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
          simp only [lastAfter, List.getLast?_cons_cons, ha]
      rw [hla] at h2 ⊢
      have := ctmRunFrom_snoc es (past ++ [e0]) st0 recs' e st' c hrun
        (by simpa [List.append_assoc] using h2)
      simp [ctmRunFrom, hstep, this]
theorem finalState_eq (recs : List StepRecord) : finalState k recs = lastAfter (initState k) recs := by
  unfold finalState lastAfter; rfl
theorem ctmRun_snoc {es : List Event} {recs : List StepRecord} (h : ctmRun S es = some recs)
    {e : Event} {st' : GState} {c : ℝ≥0∞}
    (hs : ctmStep S es (finalState k recs) e = some (st', c)) :
    ctmRun S (es ++ [e]) = some (recs ++ [⟨finalState k recs, e, st', c⟩]) := by
  unfold ctmRun at h ⊢
  rw [finalState_eq] at hs ⊢
  exact ctmRunFrom_snoc S es [] _ recs e st' c h (by simpa using hs)
theorem finalState_snoc (recs : List StepRecord) (r : StepRecord) :
    finalState k (recs ++ [r]) = r.after := by
  rw [finalState_eq, lastAfter_snoc]
theorem playCost_snoc (recs : List StepRecord) (r : StepRecord) :
    playCost (recs ++ [r]) = playCost recs + r.cost := by
  simp [playCost]
theorem ctmRun_nil : ctmRun S [] = some [] := rfl
variable {S}
theorem step_elong (hWF : WellFormedCTM S) {es : List Event} {recs : List StepRecord}
    (h : ctmRun S es = some recs) {l : ℕ} {τ : ℝ}
    (hal : ElongAllowed (finalState k recs) l) (hτ : 0 ≤ τ)
    (h2 : ∀ s ∈ Set.Ico 0 τ, 2 ≤ S.elongPlan es (finalState k recs) l s l) :
    ctmRun S (es ++ [.elong l τ]) = some (recs ++ [⟨finalState k recs, .elong l τ,
      ⟨(finalState k recs).tree.elongAt l τ, S.elongPlan es (finalState k recs) l τ⟩,
      ENNReal.ofReal ((finalState k recs).tree.OT (WTree.toReal (finalState k recs).x)
          (WTree.toReal (S.elongPlan es (finalState k recs) l 0))) +
        (finalState k recs).tree.elongCost l τ
          (fun s => WTree.toReal (S.elongPlan es (finalState k recs) l s))⟩]) := by
  apply ctmRun_snoc S h
  obtain ⟨-, -, -, hpl⟩ := hWF es recs h
  obtain ⟨hint, hmeas⟩ := hpl l hal
  simp only [ctmStep]
  rw [if_pos ⟨hal, hτ, h2⟩, if_pos ⟨fun s hs => hint s hs.1, fun v => hmeas v⟩]
theorem step_fork (hWF : WellFormedCTM S) {es : List Event} {recs : List StepRecord}
    (h : ctmRun S es = some recs) {l m : ℕ} (hal : ForkAllowed (finalState k recs) l m) :
    ctmRun S (es ++ [.fork l m]) = some (recs ++ [⟨finalState k recs, .fork l m,
      ⟨(finalState k recs).tree.fork l m (S.forkMove es (finalState k recs) l m).1,
        responseEnd (finalState k recs).x (S.forkMove es (finalState k recs) l m).2⟩,
      (finalState k recs).tree.fork l m (S.forkMove es (finalState k recs) l m).1 |>.transferCost
        (finalState k recs).x (S.forkMove es (finalState k recs) l m).2⟩]) ∧
    0 < (S.forkMove es (finalState k recs) l m).1 ∧ (S.forkMove es (finalState k recs) l m).1 ≤ 1 := by
  set G := finalState k recs
  rcases hfm : S.forkMove es G l m with ⟨δ, zs⟩
  set c : ℝ≥0∞ := if 0 < δ ∧ δ ≤ 1 ∧ (∀ z ∈ zs, (G.tree.fork l m δ).IsTransportConfig k z) ∧
      (G.tree.fork l m δ).IsIntConfig k (responseEnd G.x zs) then
      (G.tree.fork l m δ).transferCost G.x zs else ⊤ with hc
  have hstep : ctmStep S es G (.fork l m) = some (⟨G.tree.fork l m δ, responseEnd G.x zs⟩, c) := by
    simp only [ctmStep]; rw [if_pos hal]; simp only [show S.2 es G l m = (δ, zs) from hfm]; rfl
  have hrun := ctmRun_snoc S h hstep
  obtain ⟨hfin, -⟩ := hWF _ _ hrun
  rw [playCost_snoc] at hfin
  have hcfin : c ≠ ⊤ := by
    intro hc'; rw [hc'] at hfin; simp at hfin
  have hcond : 0 < δ ∧ δ ≤ 1 ∧ (∀ z ∈ zs, (G.tree.fork l m δ).IsTransportConfig k z) ∧
      (G.tree.fork l m δ).IsIntConfig k (responseEnd G.x zs) := by
    by_contra hn; exact hcfin (by rw [hc, if_neg hn])
  rw [hc, if_pos hcond] at hrun
  exact ⟨hrun, hcond.1, hcond.2.1⟩
theorem step_del (hWF : WellFormedCTM S) {es : List Event} {recs : List StepRecord}
    (h : ctmRun S es = some recs) {l : ℕ} (hal : DelAllowed (finalState k recs) l) :
    ctmRun S (es ++ [.del l]) = some (recs ++ [⟨finalState k recs, .del l,
      ⟨(finalState k recs).tree.delete l,
        responseEnd (finalState k recs).x (S.delMove es (finalState k recs) l)⟩,
      (finalState k recs).tree.transferCost (finalState k recs).x
        (S.delMove es (finalState k recs) l)⟩]) := by
  set G := finalState k recs
  set zs := S.delMove es G l with hzs
  set c : ℝ≥0∞ := if (∀ z ∈ zs, G.tree.IsTransportConfig k z) ∧
      (G.tree.delete l).IsIntConfig k (responseEnd G.x zs) then
      G.tree.transferCost G.x zs else ⊤ with hc
  have hstep : ctmStep S es G (.del l) = some (⟨G.tree.delete l, responseEnd G.x zs⟩, c) := by
    simp only [ctmStep]; rw [if_pos hal]
  have hrun := ctmRun_snoc S h hstep
  obtain ⟨hfin, -⟩ := hWF _ _ hrun
  rw [playCost_snoc] at hfin
  have hcfin : c ≠ ⊤ := by
    intro hc'; rw [hc'] at hfin; simp at hfin
  have hcond : (∀ z ∈ zs, G.tree.IsTransportConfig k z) ∧
      (G.tree.delete l).IsIntConfig k (responseEnd G.x zs) := by
    by_contra hn; exact hcfin (by rw [hc, if_neg hn])
  rw [hc, if_pos hcond] at hrun
  exact hrun
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
noncomputable section
structure Know (k : ℕ) where
  pos : Fin k → List ℕ
  vis : Finset (List ℕ)
  dg : List ℕ → ℕ
structure Ctl (k : ℕ) where
  es : List Event
  img : ℕ → List ℕ
  ter : ℕ → List ℕ
  tgt : Fin k → ℕ
  slot : Fin k → ℕ
structure St (k : ℕ) where
  K : Know k
  C : Ctl k
variable {k : ℕ} (S : CTMStrategy k)
def recsOf (es : List Event) : List StepRecord := (ctmRun S es).getD []
def gst (es : List Event) : GState := finalState k (recsOf S es)
def eps (T : WTree) (img : ℕ → List ℕ) (v : ℕ) : ℝ :=
  if v = T.root then 0 else T.len v - (((img v).length : ℝ) - (img (T.par v)).length)
def Mined (K : Know k) (a : List ℕ) : Prop := ∀ i < K.dg a, a ++ [i] ∈ K.vis
def CanR1 (st : St k) (r : Fin k) : Prop :=
  ∃ i, i < st.K.dg (st.K.pos r) ∧ st.K.pos r ++ [i] ∉ st.K.vis ∧
    st.C.ter (st.C.tgt r) <+: st.K.pos r
def Free (st : St k) (r : Fin k) : Prop :=
  st.K.pos r ≠ st.C.img (st.C.tgt r) ∨ CanR1 st r
def Committed (st : St k) (u : ℕ) (r' : Fin k) : Prop :=
  st.C.tgt r' = u ∧ st.C.ter u <+: st.K.pos r' ∧ st.K.pos r' ≠ st.C.img u
def branchIdx (st : St k) (u : ℕ) (r' : Fin k) : ℕ := (st.K.pos r').getD (st.C.img u).length 0
def Jset (st : St k) (u : ℕ) : Finset ℕ :=
  (Finset.univ.filter (Committed st u)).image (branchIdx st u)
def rm (T : WTree) (s : Fin k → ℕ) (x' : ℕ → ℕ) : Fin k → ℕ :=
  if h : ∃ s' : Fin k → ℕ, (∀ r, s' r ∈ T.V) ∧ (∀ v, cnt s' v = x' v) ∧
      ∑ r, tdist T (s r) (s' r) ≤ T.OT (WTree.toReal (cnt s)) (WTree.toReal x') then h.choose
  else s
def blockTime (plan : ℝ → ℕ → ℕ) (u : ℕ) (τ₁ : ℝ) : ℝ :=
  if ∀ s ∈ Set.Ico 0 τ₁, 2 ≤ plan s u then τ₁
  else if h : ∃ s₀ ∈ Set.Ico 0 τ₁, plan s₀ u < 2 ∧ ∀ s ∈ Set.Ico 0 s₀, 2 ≤ plan s u then
    h.choose else 0
def delStep (st : St k) (u : ℕ) : St k :=
  if u ≠ (gst S st.C.es).tree.root ∧ ∃ ℓ ∈ (gst S st.C.es).tree.leaves, ℓ ≠ u then
    ⟨st.K, { st.C with
      es := st.C.es ++ [Event.del u]
      slot := rm (gst S st.C.es).tree st.C.slot (gst S (st.C.es ++ [Event.del u])).x
      tgt := fun r' => if st.C.tgt r' = u then
          rm (gst S st.C.es).tree st.C.slot (gst S (st.C.es ++ [Event.del u])).x r'
        else st.C.tgt r' }⟩
  else st
def forkStep (st : St k) (u : ℕ) : St k :=
  let c := (Jset st u).card
  let Js := (Jset st u).sort (· ≤ ·)
  let es' := st.C.es ++ [Event.fork u c]
  let s' := rm (gst S es').tree st.C.slot (gst S es').x
  let fr := (gst S st.C.es).tree.fresh
  ⟨st.K, { es := es'
           slot := s'
           tgt := fun r' => if Committed st u r' then fr + Js.idxOf (branchIdx st u r')
             else if st.C.tgt r' = u then s' r' else st.C.tgt r'
           img := fun v => if fr ≤ v ∧ v < fr + c then st.C.img u else st.C.img v
           ter := fun v => if fr ≤ v ∧ v < fr + c then st.C.img u ++ [Js.getD (v - fr) 0]
             else st.C.ter v }⟩
def elongTau (st : St k) (u : ℕ) : ℝ :=
  blockTime (S.elongPlan st.C.es (gst S st.C.es) u) u
    (min (1 - eps (gst S st.C.es).tree st.C.img u) ((gst S st.C.es).tree.len u))
def elongStep (st : St k) (u : ℕ) : St k :=
  ⟨st.K, { st.C with
    es := st.C.es ++ [Event.elong u (elongTau S st u)]
    slot := rm (gst S st.C.es).tree st.C.slot
      (gst S (st.C.es ++ [Event.elong u (elongTau S st u)])).x }⟩
def rstep (st : St k) (r : Fin k) : St k :=
  if st.C.slot r ≠ st.C.tgt r then
    ⟨st.K, { st.C with tgt := Function.update st.C.tgt r (st.C.slot r) }⟩
  else if h : ∃ r', st.C.tgt r' = st.C.tgt r ∧ st.C.slot r' ≠ st.C.tgt r then
    ⟨st.K, { st.C with
      slot := Function.update (Function.update st.C.slot r (st.C.slot h.choose)) h.choose
        (st.C.tgt r)
      tgt := Function.update st.C.tgt r (st.C.slot h.choose) }⟩
  else if st.C.ter (st.C.tgt r) = st.C.img (st.C.tgt r) then
    if (Jset st (st.C.tgt r)).card = 0 then delStep S st (st.C.tgt r)
    else if (Jset st (st.C.tgt r)).card = 1 then
      ⟨st.K, { st.C with
        ter := Function.update st.C.ter (st.C.tgt r)
          (st.C.img (st.C.tgt r) ++ [(Jset st (st.C.tgt r)).sum id]) }⟩
    else forkStep S st (st.C.tgt r)
  else if ¬ ∃ r', Committed st (st.C.tgt r) r' then delStep S st (st.C.tgt r)
  else if st.C.tgt r = (gst S st.C.es).tree.root ∨
      1 ≤ eps (gst S st.C.es).tree st.C.img (st.C.tgt r) then
    ⟨st.K, { st.C with img := Function.update st.C.img (st.C.tgt r) (st.C.ter (st.C.tgt r)) }⟩
  else elongStep S st (st.C.tgt r)
def iter (st : St k) (r : Fin k) (n : ℕ) : St k := (fun s => rstep S s r)^[n] st
def resolve (st : St k) (r : Fin k) : St k :=
  if h : ∃ n, Free (iter S st r n) r then iter S st r (Nat.find h) else st
def chooseMove (st : St k) (r : Fin k) : Move :=
  if h : ∃ i, i < st.K.dg (st.K.pos r) ∧ st.K.pos r ++ [i] ∉ st.K.vis ∧
      st.C.ter (st.C.tgt r) <+: st.K.pos r then some (Nat.find h)
  else if st.K.pos r <+: st.C.img (st.C.tgt r) then
    some ((st.C.img (st.C.tgt r)).getD (st.K.pos r).length 0)
  else none
def moveTarget (a : List ℕ) (mv : Move) : List ℕ :=
  match mv with
  | none => a.dropLast
  | some i => a ++ [i]
def applyEntry (st : St k) (e : HistEntry k) : St k :=
  ⟨⟨Function.update st.K.pos e.1 (moveTarget (st.K.pos e.1) e.2.1),
    insert (moveTarget (st.K.pos e.1) e.2.1) st.K.vis,
    Function.update st.K.dg (moveTarget (st.K.pos e.1) e.2.1) e.2.2⟩, st.C⟩
def initSt (d0 : ℕ) : St k :=
  ⟨⟨fun _ => [], {[]}, fun a => if a = [] then d0 else 0⟩,
    ⟨[], fun _ => [], fun _ => [], fun _ => 0, fun _ => 0⟩⟩
def replay (d0 : ℕ) (hist : List (HistEntry k)) : St k :=
  hist.foldl (fun st e => applyEntry (resolve S st e.1) e) (initSt d0)
def alg : ExplorationAlgorithm k := fun d0 hist i => chooseMove (resolve S (replay S d0 hist) i) i
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} (S : CTMStrategy k) (T : ExpTree)
abbrev Tc (st : St k) : WTree := (gst S st.C.es).tree
abbrev xc (st : St k) : ℕ → ℕ := (gst S st.C.es).x
structure Inv (st : St k) : Prop where
  run : ∃ recs, ctmRun S st.C.es = some recs ∧ ∀ rc ∈ recs, rc.after.tree.DepthLE (T.depth : ℝ)
  root0 : (Tc S st).root = 0
  vis_sub : st.K.vis ⊆ T.nodes
  root_vis : [] ∈ st.K.vis
  vis_pre : ∀ a ∈ st.K.vis, ∀ b, b <+: a → b ∈ st.K.vis
  dg_eq : ∀ a ∈ st.K.vis, st.K.dg a = T.deg a
  pos_vis : ∀ r, st.K.pos r ∈ st.K.vis
  img_vis : ∀ v ∈ (Tc S st).V, st.C.img v ∈ st.K.vis
  img_par : ∀ v ∈ (Tc S st).V, v ≠ (Tc S st).root → st.C.img ((Tc S st).par v) <+: st.C.img v
  eps_nn : ∀ v ∈ (Tc S st).V, 0 ≤ eps (Tc S st) st.C.img v
  eps_le : ∀ v ∈ (Tc S st).V, eps (Tc S st) st.C.img v ≤ 1
  eps_zero : ∀ v ∈ (Tc S st).V, eps (Tc S st) st.C.img v ≠ 0 →
    v ∈ (Tc S st).leaves ∧ st.C.ter v ≠ st.C.img v
  ter_vis : ∀ u ∈ (Tc S st).leaves, st.C.ter u ∈ st.K.vis
  img_ter : ∀ u ∈ (Tc S st).leaves, st.C.img u <+: st.C.ter u
  ter_len : ∀ u ∈ (Tc S st).leaves, (st.C.ter u).length ≤ (st.C.img u).length + 1
  ter_inc : ∀ u ∈ (Tc S st).leaves, ∀ w ∈ (Tc S st).leaves, u ≠ w → ¬ st.C.ter u <+: st.C.ter w
  TER : ∀ b ∈ st.K.vis, ¬ Mined st.K b → ∃ u ∈ (Tc S st).leaves, st.C.ter u <+: b
  NA : ∀ b ∈ st.K.vis, ¬ Mined st.K b →
    ∃ r, b <+: st.K.pos r ∧ st.C.ter (st.C.tgt r) <+: st.K.pos r
  tgt_leaf : ∀ r, st.C.tgt r ∈ (Tc S st).leaves
  slot_leaf : ∀ r, st.C.slot r ∈ (Tc S st).leaves
  cnt_slot : ∀ v, cnt st.C.slot v = xc S st v
def Phi (st : St k) : ℝ := ∑ r, (rdist (st.K.pos r) (st.C.img (st.C.tgt r)) : ℝ)
def Pd (st : St k) : ℝ := ∑ r, (rdist (st.C.img (st.C.tgt r)) (st.C.img (st.C.slot r)) : ℝ)
def Qp (st : St k) : ℝ := ∑ u ∈ (Tc S st).leaves, eps (Tc S st) st.C.img u * (xc S st u : ℝ)
def Psi (st : St k) : ℝ := Phi st + Pd st + Qp S st
def cost (st : St k) : ℝ := (playCost (recsOf S st.C.es)).toReal
def POT (N : ℕ) (st : St k) : Prop :=
  (N : ℝ) + Psi S st ≤ 2 * ((st.K.vis.card : ℝ) - 1) + 3 * cost S st + k * (st.C.img 0).length
def lam (st : St k) : ℝ :=
  if h : ((Tc S st).leaves.erase (Tc S st).root).Nonempty then
    ((Tc S st).leaves.erase (Tc S st).root).inf' h (Tc S st).len else 1
def mu (F : ℝ → ℝ) (p : List ℕ) (st : St k) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (((Tc S st).leaves.filter (fun w => st.C.ter w = st.C.img w ∧ st.C.img w = p)).card,
   toLex ((Tc S st).leaves.card,
   toLex (((Tc S st).leaves.filter (fun w => w ≠ (Tc S st).root ∧ st.C.ter w ≠ st.C.img w ∧
      eps (Tc S st) st.C.img w < 1)).card,
   toLex (⌈(F (T.depth : ℝ) - cost S st) / lam S st⌉₊,
     (Finset.univ.filter (fun r => st.C.slot r ≠ st.C.tgt r)).card))))
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
theorem pre_total {a b c : List ℕ} (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le ha hb h)
  · exact Or.inr (List.prefix_of_prefix_length_le hb ha h)
theorem pre_snoc {a b : List ℕ} {j : ℕ} (h : a <+: b ++ [j]) : a <+: b ∨ a = b ++ [j] := by
  rcases le_or_gt a.length b.length with h1 | h1
  · exact Or.inl (List.prefix_of_prefix_length_le h (List.prefix_append _ _) h1)
  · right; exact h.eq_of_length (by have := h.length_le; simp at this ⊢; omega)
theorem pre_eq_of_len {a b : List ℕ} (h : a <+: b) (hl : b.length ≤ a.length) : a = b :=
  h.eq_of_length (le_antisymm h.length_le hl)
theorem pre_child {b c : List ℕ} (h : b <+: c) (hne : b ≠ c) : b ++ [c.getD b.length 0] <+: c :=
  (step_down h hne).1
theorem pre_dropLast {b a : List ℕ} (h : b <+: a) (hne : b ≠ a) : b <+: a.dropLast := by
  have hl : b.length < a.length := by
    rcases lt_or_eq_of_le h.length_le with h1 | h1
    · exact h1
    · exact absurd (h.eq_of_length h1) hne
  exact List.prefix_of_prefix_length_le h (List.dropLast_prefix a) (by simp; omega)
theorem root_leaf_V (T : WTree) (hT : T.IsGameTree) (h : T.root ∈ T.leaves) :
    ∀ v ∈ T.V, v = T.root := by
  intro v hv
  rcases desc_eq_or_child hT hv (desc_root hT hv) with h1 | ⟨c, hc, -⟩
  · exact h1
  · rw [(mem_leaves.1 h).2] at hc; simp at hc
theorem sum_telescope (T : WTree) (hT : T.IsGameTree) (f : ℕ → ℝ) :
    ∀ v ∈ T.V, ∑ u ∈ T.pathVerts v T.root, (f u - f (T.par u)) = f v - f T.root := by
  suffices H : ∀ n, ∀ v ∈ T.V, depthFn T v = n →
      ∑ u ∈ T.pathVerts v T.root, (f u - f (T.par u)) = f v - f T.root by
    intro v hv; exact H _ v hv rfl
  intro n
  induction n with
  | zero =>
    intro v hv h0
    rw [(depthFn_eq_zero hT hv).1 h0, pathVerts_self hT]; simp
  | succ n ih =>
    intro v hv hn
    have hvr : v ≠ T.root := by
      intro h; rw [h, depthFn_root hT] at hn; omega
    rw [pathVerts_insert hT hv (desc_root hT hv) hvr]
    have hpv : T.par v ∈ T.V := par_mem hT hv
    have hnot : v ∉ T.pathVerts (T.par v) T.root := by
      rw [mem_pathVerts]; rintro ⟨-, h1, -, -⟩
      have := desc_dep_le hT hpv h1
      have := depthFn_par hT hv hvr; omega
    rw [Finset.sum_insert hnot, ih (T.par v) hpv (by have := depthFn_par hT hv hvr; omega)]
    ring
theorem eps_sum_le_OT (T : WTree) (hT : T.IsGameTree) (e : ℕ → ℝ)
    (he0 : ∀ w ∈ T.leaves, 0 ≤ e w) (he1 : ∀ w ∈ T.leaves, w ≠ T.root → e w ≤ T.len w)
    (her : ∀ w ∈ T.leaves, w = T.root → e w = 0) (x x' : ℕ → ℕ) :
    ∑ w ∈ T.leaves, e w * ((x' w : ℝ) - x w) ≤
      T.OT (WTree.toReal x) (WTree.toReal x') := by
  unfold WTree.OT
  calc ∑ w ∈ T.leaves, e w * ((x' w : ℝ) - x w)
      ≤ ∑ w ∈ T.leaves.erase T.root,
          T.len w * |T.mass (WTree.toReal x) w - T.mass (WTree.toReal x') w| := by
        have hsplit : ∑ w ∈ T.leaves, e w * ((x' w : ℝ) - x w) =
            ∑ w ∈ T.leaves.erase T.root, e w * ((x' w : ℝ) - x w) := by
          by_cases hr : T.root ∈ T.leaves
          · exact (Finset.sum_erase _ (by rw [her _ hr rfl, zero_mul])).symm
          · rw [Finset.erase_eq_of_notMem hr]
        rw [hsplit]
        apply Finset.sum_le_sum
        intro w hw
        have hwL := Finset.mem_of_mem_erase hw
        have hwr := Finset.ne_of_mem_erase hw
        rw [mass_leaf hT _ hwL, mass_leaf hT _ hwL]
        simp only [WTree.toReal]
        have h0 := he0 w hwL; have h1 := he1 w hwL hwr
        rw [abs_sub_comm]
        calc e w * ((x' w : ℝ) - x w) ≤ e w * |(x' w : ℝ) - x w| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) h0
          _ ≤ T.len w * |(x' w : ℝ) - x w| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw; rw [Finset.mem_erase] at hw ⊢; exact ⟨hw.1, leaves_subset hw.2⟩
        · intro w hw _
          have := len_pos hT (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
          positivity
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21.H2L
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {T : WTree}
def E (T : WTree) (d : ℕ → ℤ) (u : ℕ) : ℤ := ∑ v ∈ T.V.filter (fun v => T.Desc v u), d v
lemma E_eq (hT : T.IsGameTree) (d : ℕ → ℤ) {u : ℕ} (hu : u ∈ T.V) :
    E T d u = d u + ∑ c ∈ T.children u, E T d c := by
  have h := mass_eq hT (fun v => (d v : ℝ)) hu
  have h1 : ∀ w, T.mass (fun v => (d v : ℝ)) w = (E T d w : ℝ) := by
    intro w; unfold WTree.mass E; push_cast; rfl
  rw [h1] at h
  simp_rw [h1] at h
  exact_mod_cast h
lemma E_neg (d : ℕ → ℤ) (u : ℕ) : E T (fun x => - d x) u = - E T d u := by
  unfold E; rw [Finset.sum_neg_distrib]
lemma sandwich (hT : T.IsGameTree) {m c u : ℕ} (hc : c ∈ T.children m) (h1 : T.Desc c u)
    (h2 : T.Desc u m) : u = c ∨ u = m := by
  have hcV := child_mem_V hc
  have huV := desc_mem hT hcV h1
  have hd := child_dep hT hc
  by_cases huc : u = c
  · exact Or.inl huc
  right
  have h3 := desc_dep_lt hT hcV h1 (Ne.symm huc)
  by_contra hum
  have h4 := desc_dep_lt hT huV h2 hum
  omega
lemma descent (hT : T.IsGameTree) (d : ℕ → ℤ) : ∀ c ∈ T.V, 1 ≤ E T d c →
    ∃ a ∈ T.V, T.Desc a c ∧ 1 ≤ d a ∧ ∀ u, T.Desc a u → T.Desc u c → 1 ≤ E T d u := by
  refine tree_induction (P := fun c => 1 ≤ E T d c →
    ∃ a ∈ T.V, T.Desc a c ∧ 1 ≤ d a ∧ ∀ u, T.Desc a u → T.Desc u c → 1 ≤ E T d u) hT ?_
  intro u hu ih he
  by_cases hdu : 1 ≤ d u
  · refine ⟨u, hu, desc_refl u, hdu, fun w h1 h2 => ?_⟩
    have := desc_antisymm hT hu h1 h2
    rw [← this]; exact he
  · have hsum : 1 ≤ ∑ c ∈ T.children u, E T d c := by
      have := E_eq hT d hu; omega
    obtain ⟨c, hc, hcE⟩ : ∃ c ∈ T.children u, 1 ≤ E T d c := by
      by_contra hne
      push Not at hne
      have : ∑ c ∈ T.children u, E T d c ≤ 0 :=
        Finset.sum_nonpos (fun c hc => by have := hne c hc; omega)
      omega
    obtain ⟨a, haV, hac, hda, hpath⟩ := ih c hc hcE
    refine ⟨a, haV, desc_trans hac (desc_of_child hc), hda, fun w h1 h2 => ?_⟩
    rcases desc_chain h1 hac with h3 | h3
    · exact hpath w h1 h3
    · rcases sandwich hT hc h3 h2 with h4 | h4
      · rw [h4]; exact hcE
      · rw [h4]; exact he
lemma descent_neg (hT : T.IsGameTree) (d : ℕ → ℤ) : ∀ c ∈ T.V, E T d c ≤ -1 →
    ∃ v ∈ T.V, T.Desc v c ∧ d v ≤ -1 ∧ ∀ u, T.Desc v u → T.Desc u c → E T d u ≤ -1 := by
  intro c hc hEc
  obtain ⟨v, hv, hvc, hdv, hp⟩ := descent hT (fun x => - d x) c hc (by rw [E_neg]; omega)
  refine ⟨v, hv, hvc, by omega, fun u h1 h2 => ?_⟩
  have := hp u h1 h2
  rw [E_neg] at this; omega
lemma side (hT : T.IsGameTree) {P : ℕ → Prop} {m ca a v : ℕ} (hca : ca ∈ T.children m)
    (ha : T.Desc a ca) (hpath : ∀ u, T.Desc a u → T.Desc u ca → P u) (hv : T.Desc v m) :
    ∀ u, T.Desc a u → ¬ T.Desc v u → P u := by
  intro u h1 h2
  rcases desc_chain h1 ha with h3 | h3
  · exact hpath u h1 h3
  · rcases desc_chain h3 (desc_of_child hca) with h4 | h4
    · rcases sandwich hT hca h3 h4 with h5 | h5
      · rw [h5]; exact hpath _ ha (desc_refl _)
      · rw [h5] at h2; exact absurd hv h2
    · exact absurd (desc_trans hv h4) h2
lemma signs (s : Finset ℕ) (f : ℕ → ℤ) (hs : ∑ c ∈ s, f c = 0) {c0 : ℕ} (hc0 : c0 ∈ s)
    (h : f c0 ≠ 0) : (∃ c ∈ s, 1 ≤ f c) ∧ (∃ c ∈ s, f c ≤ -1) := by
  have hsplit := Finset.add_sum_erase s f hc0
  constructor
  · by_contra hn; push Not at hn
    have : ∑ c ∈ s.erase c0, f c ≤ 0 :=
      Finset.sum_nonpos (fun c hc => by have := hn c (Finset.mem_of_mem_erase hc); omega)
    have := hn c0 hc0; omega
  · by_contra hn; push Not at hn
    have : 0 ≤ ∑ c ∈ s.erase c0, f c :=
      Finset.sum_nonneg (fun c hc => by have := hn c (Finset.mem_of_mem_erase hc); omega)
    have := hn c0 hc0; omega
lemma find_pair (hT : T.IsGameTree) (d : ℕ → ℤ) (h0 : E T d T.root = 0)
    (hne : ∃ w ∈ T.V, d w ≠ 0) :
    ∃ a ∈ T.V, ∃ v ∈ T.V, 1 ≤ d a ∧ d v ≤ -1 ∧
      (∀ u, T.Desc a u → ¬ T.Desc v u → 1 ≤ E T d u) ∧
      (∀ u, T.Desc v u → ¬ T.Desc a u → E T d u ≤ -1) := by
  set M := T.V.filter (fun m => E T d m = 0 ∧ ∃ w ∈ T.V, T.Desc w m ∧ d w ≠ 0) with hM
  have hMne : M.Nonempty := by
    obtain ⟨w, hw, hdw⟩ := hne
    exact ⟨T.root, by
      simp only [hM, Finset.mem_filter]
      exact ⟨root_mem hT, h0, w, hw, desc_root hT hw, hdw⟩⟩
  obtain ⟨m, hmM, hmax⟩ := Finset.exists_max_image M (depthFn T) hMne
  simp only [hM, Finset.mem_filter] at hmM hmax
  obtain ⟨hmV, hEm, w, hwV, hwm, hdw⟩ := hmM
  have hsum := E_eq hT d hmV
  rw [hEm] at hsum
  rcases lt_trichotomy (d m) 0 with hlt | heq | hgt
  · obtain ⟨c, hc, hcE⟩ : ∃ c ∈ T.children m, 1 ≤ E T d c := by
      by_contra hn; push Not at hn
      have : ∑ c ∈ T.children m, E T d c ≤ 0 :=
        Finset.sum_nonpos (fun c hc => by have := hn c hc; omega)
      omega
    obtain ⟨a, ha, hac, hda, hp⟩ := descent hT d c (child_mem_V hc) hcE
    refine ⟨a, ha, m, hmV, hda, by omega, side hT hc hac hp (desc_refl m), ?_⟩
    intro u h1 h2
    exact absurd (desc_trans (desc_trans hac (desc_of_child hc)) h1) h2
  · have hwne : w ≠ m := by rintro rfl; exact hdw heq
    rcases desc_eq_or_child hT hwV hwm with h | ⟨c0, hc0, hwc0⟩
    · exact absurd h hwne
    have hE0 : E T d c0 ≠ 0 := by
      intro hEc
      have := hmax c0 ⟨child_mem_V hc0, hEc, w, hwV, hwc0, hdw⟩
      rw [child_dep hT hc0] at this; omega
    have hs0 : ∑ c ∈ T.children m, E T d c = 0 := by omega
    obtain ⟨⟨c1, hc1, hE1⟩, ⟨c2, hc2, hE2⟩⟩ := signs _ _ hs0 hc0 hE0
    obtain ⟨a, ha, hac, hda, hp⟩ := descent hT d c1 (child_mem_V hc1) hE1
    obtain ⟨v, hv, hvc, hdv, hq⟩ := descent_neg hT d c2 (child_mem_V hc2) hE2
    exact ⟨a, ha, v, hv, hda, hdv, side hT hc1 hac hp (desc_trans hvc (desc_of_child hc2)),
      side hT hc2 hvc hq (desc_trans hac (desc_of_child hc1))⟩
  · obtain ⟨c, hc, hcE⟩ : ∃ c ∈ T.children m, E T d c ≤ -1 := by
      by_contra hn; push Not at hn
      have : 0 ≤ ∑ c ∈ T.children m, E T d c :=
        Finset.sum_nonneg (fun c hc => by have := hn c hc; omega)
      omega
    obtain ⟨v, hv, hvc, hdv, hp⟩ := descent_neg hT d c (child_mem_V hc) hcE
    refine ⟨m, hmV, v, hv, by omega, hdv, ?_, side hT hc hvc hp (desc_refl m)⟩
    intro u h1 h2
    exact absurd (desc_trans (desc_trans hvc (desc_of_child hc)) h1) h2
end
end CollectiveTreeExploration.Async.T21.H2L


namespace CollectiveTreeExploration.Async.T21.H2L
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {T : WTree}
lemma cnt_eq {k : ℕ} (s : Fin k → ℕ) (w : ℕ) :
    (cnt s w : ℤ) = ∑ r, if s r = w then (1 : ℤ) else 0 := by
  unfold cnt; rw [Finset.card_filter]; push_cast; rfl
lemma sum_update {k : ℕ} (s : Fin k → ℕ) (r : Fin k) (v : ℕ) (g : ℕ → ℤ) :
    ∑ r', g (Function.update s r v r') = ∑ r', g (s r') - g (s r) + g v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ (fun r' => g (s r')) (Finset.mem_univ r)]
  have : ∑ x ∈ Finset.univ.erase r, g (Function.update s r v x) =
      ∑ x ∈ Finset.univ.erase r, g (s x) :=
    Finset.sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
  rw [this, Function.update_self]; ring
lemma cnt_update {k : ℕ} (s : Fin k → ℕ) (r : Fin k) (v w : ℕ) :
    (cnt (Function.update s r v) w : ℤ) =
      cnt s w - (if s r = w then 1 else 0) + (if v = w then 1 else 0) := by
  rw [cnt_eq, cnt_eq, sum_update s r v (fun x => if x = w then (1 : ℤ) else 0)]
def dZ {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) (v : ℕ) : ℤ := (cnt s v : ℤ) - x' v
def mu (T : WTree) {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) : ℕ := ∑ v ∈ T.V, (dZ s x' v).natAbs
lemma sum_cnt (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T.V) :
    ∑ v ∈ T.V, cnt s v = k := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k))) (t := T.V)
    (f := s) (fun r _ => hs r)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm
lemma cnt_out {k : ℕ} (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T.V) {v : ℕ} (hv : v ∉ T.V) :
    cnt s v = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ h; exact hv (h ▸ hs r)
lemma E_root (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T.V)
    (x' : ℕ → ℕ) (hx'sum : ∑ v ∈ T.V, x' v = k) : E T (dZ s x') T.root = 0 := by
  unfold E
  have hf : T.V.filter (fun v => T.Desc v T.root) = T.V := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hv => desc_root hT hv
  rw [hf]; unfold dZ
  rw [Finset.sum_sub_distrib]
  have h1 := sum_cnt hT s hs
  have h2 : (∑ v ∈ T.V, (cnt s v : ℤ)) = (k : ℤ) := by exact_mod_cast h1
  have h3 : (∑ v ∈ T.V, (x' v : ℤ)) = (k : ℤ) := by exact_mod_cast hx'sum
  rw [h2, h3, sub_self]
lemma mass_sub {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) (u : ℕ) :
    T.mass (WTree.toReal (cnt s)) u - T.mass (WTree.toReal x') u = (E T (dZ s x') u : ℝ) := by
  unfold WTree.mass WTree.toReal E dZ
  push_cast
  rw [← Finset.sum_sub_distrib]
lemma OT_eq {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) :
    T.OT (WTree.toReal (cnt s)) (WTree.toReal x') =
      ∑ u ∈ T.V.erase T.root, T.len u * |(E T (dZ s x') u : ℝ)| := by
  unfold WTree.OT
  exact Finset.sum_congr rfl (fun u _ => by rw [mass_sub])
lemma len_nonneg (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V.erase T.root) : 0 ≤ T.len u := by
  rw [Finset.mem_erase] at hu
  exact (len_pos hT hu.2 hu.1).le
lemma tdist_self (a : ℕ) : tdist T a a = 0 := by
  unfold tdist; simp
lemma tdist_triangle (hT : T.IsGameTree) (a b c : ℕ) :
    tdist T a c ≤ tdist T a b + tdist T b c := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (len_nonneg hT hu)
  exact abs_sub_le _ _ _
lemma OT_nonneg' (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) :
    0 ≤ T.OT (WTree.toReal (cnt s)) (WTree.toReal x') := by
  unfold WTree.OT
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (len_nonneg hT hu) (abs_nonneg _))
lemma dZ_update {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) (r : Fin k) (v w : ℕ) :
    dZ (Function.update s r v) x' w =
      dZ s x' w - (if s r = w then 1 else 0) + (if v = w then 1 else 0) := by
  unfold dZ; rw [cnt_update]; ring
lemma E_update (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) (r : Fin k) (v u : ℕ)
    (ha : s r ∈ T.V) (hv : v ∈ T.V) :
    E T (dZ (Function.update s r v) x') u =
      E T (dZ s x') u - (if T.Desc (s r) u then 1 else 0) + (if T.Desc v u then 1 else 0) := by
  unfold E
  simp_rw [dZ_update]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [Finset.mem_filter, ha, hv]
lemma step (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (x' : ℕ → ℕ) (r : Fin k) (v : ℕ)
    (ha : s r ∈ T.V) (hv : v ∈ T.V)
    (hA : ∀ u, T.Desc (s r) u → ¬ T.Desc v u → 1 ≤ E T (dZ s x') u)
    (hB : ∀ u, T.Desc v u → ¬ T.Desc (s r) u → E T (dZ s x') u ≤ -1) :
    T.OT (WTree.toReal (cnt s)) (WTree.toReal x') =
      tdist T (s r) v + T.OT (WTree.toReal (cnt (Function.update s r v))) (WTree.toReal x') := by
  rw [OT_eq, OT_eq]
  unfold tdist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [E_update hT s x' r v u ha hv, ← mul_add]
  congr 1
  by_cases h1 : T.Desc (s r) u <;> by_cases h2 : T.Desc v u
  · simp [h1, h2]
  · have := hA u h1 h2
    have h3 : (1 : ℝ) ≤ (E T (dZ s x') u : ℝ) := by exact_mod_cast this
    simp only [h1, h2, if_true, if_false]
    push_cast
    generalize (E T (dZ s x') u : ℝ) = e at h3 ⊢
    try simp only [sub_zero, add_zero]
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ e), abs_of_nonneg (by linarith : (0:ℝ) ≤ e - 1), abs_one]
    ring
  · have := hB u h2 h1
    have h3 : (E T (dZ s x') u : ℝ) ≤ -1 := by exact_mod_cast this
    simp only [h1, h2, if_true, if_false]
    push_cast
    generalize (E T (dZ s x') u : ℝ) = e at h3 ⊢
    try simp only [sub_zero, add_zero, zero_sub, abs_neg]
    rw [abs_of_nonpos (by linarith : e ≤ 0), abs_of_nonpos (by linarith : e + 1 ≤ 0), abs_one]
    ring
  · simp [h1, h2]
theorem rematch_aux (hT : T.IsGameTree) {k : ℕ} (x' : ℕ → ℕ) (hx'V : ∀ v, v ∉ T.V → x' v = 0)
    (hx'sum : ∑ v ∈ T.V, x' v = k) : ∀ n : ℕ, ∀ s : Fin k → ℕ, (∀ r, s r ∈ T.V) →
    mu T s x' = n →
    ∃ s' : Fin k → ℕ, (∀ r, s' r ∈ T.V) ∧ (∀ v, cnt s' v = x' v) ∧
      ∑ r, tdist T (s r) (s' r) ≤ T.OT (WTree.toReal (cnt s)) (WTree.toReal x') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hmu
  by_cases h0 : ∀ v ∈ T.V, dZ s x' v = 0
  · refine ⟨s, hs, fun v => ?_, ?_⟩
    · by_cases hv : v ∈ T.V
      · have := h0 v hv; unfold dZ at this; omega
      · rw [cnt_out s hs hv, hx'V v hv]
    · simp only [tdist_self, Finset.sum_const_zero]
      exact OT_nonneg' hT s x'
  push Not at h0
  obtain ⟨a, haV, v, hvV, hda, hdv, hA, hB⟩ :=
    find_pair hT (dZ s x') (E_root hT s hs x' hx'sum) h0
  obtain ⟨r, hr⟩ : ∃ r, s r = a := by
    by_contra hn; push Not at hn
    have : cnt s a = 0 := by
      unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; exact hn r
    unfold dZ at hda; rw [this] at hda; omega
  have hav : a ≠ v := by rintro rfl; omega
  set s1 := Function.update s r v with hs1def
  have hs1 : ∀ r', s1 r' ∈ T.V := by
    intro r'
    by_cases h : r' = r
    · rw [h, hs1def, Function.update_self]; exact hvV
    · rw [hs1def, Function.update_of_ne h]; exact hs r'
  have hlt : mu T s1 x' < n := by
    rw [← hmu]
    unfold mu
    apply Finset.sum_lt_sum
    · intro w _
      rw [hs1def, dZ_update, hr]
      by_cases hwa : a = w
      · subst hwa; rw [if_pos rfl, if_neg (Ne.symm hav)]; omega
      · rw [if_neg hwa]
        by_cases hwv : v = w
        · subst hwv; rw [if_pos rfl]; omega
        · rw [if_neg hwv]; omega
    · refine ⟨a, haV, ?_⟩
      rw [hs1def, dZ_update, hr, if_pos rfl, if_neg (Ne.symm hav)]; omega
  obtain ⟨s', hs', hc', hsum'⟩ := ih _ hlt s1 hs1 rfl
  refine ⟨s', hs', hc', ?_⟩
  have hstep := step hT s x' r v (hr ▸ haV) hvV (by rw [hr]; exact hA) (by rw [hr]; exact hB)
  have hsingle : ∑ r', tdist T (s r') (s1 r') = tdist T (s r) v := by
    rw [Finset.sum_eq_single r]
    · rw [hs1def, Function.update_self]
    · intro b _ hb; rw [hs1def, Function.update_of_ne hb, tdist_self]
    · intro h; exact absurd (Finset.mem_univ r) h
  calc ∑ r', tdist T (s r') (s' r')
      ≤ ∑ r', (tdist T (s r') (s1 r') + tdist T (s1 r') (s' r')) :=
        Finset.sum_le_sum (fun r' _ => tdist_triangle hT _ _ _)
    _ = tdist T (s r) v + ∑ r', tdist T (s1 r') (s' r') := by
        rw [Finset.sum_add_distrib, hsingle]
    _ ≤ tdist T (s r) v + T.OT (WTree.toReal (cnt s1)) (WTree.toReal x') := by linarith
    _ = T.OT (WTree.toReal (cnt s)) (WTree.toReal x') := hstep.symm
end
end CollectiveTreeExploration.Async.T21.H2L


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators
open Classical
noncomputable section
theorem rematch (T : WTree) (hT : T.IsGameTree) {k : ℕ} (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T.V)
    (x' : ℕ → ℕ) (hx'V : ∀ v, v ∉ T.V → x' v = 0) (hx'sum : ∑ v ∈ T.V, x' v = k) :
    ∃ s' : Fin k → ℕ, (∀ r, s' r ∈ T.V) ∧ (∀ v, cnt s' v = x' v) ∧
      ∑ r, tdist T (s r) (s' r) ≤ T.OT (WTree.toReal (cnt s)) (WTree.toReal x') :=
  H2L.rematch_aux hT x' hx'V hx'sum _ s hs rfl
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators
open Classical
noncomputable section
private lemma lcpLen_ge : ∀ {c p q : List ℕ}, c <+: p → c <+: q → c.length ≤ lcpLen p q
  | [], _, _, _, _ => Nat.zero_le _
  | x :: cs, p, q, hp, hq => by
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨t', rfl⟩ := hq
    have := lcpLen_ge (c := cs) (p := cs ++ t) (q := cs ++ t') ⟨t, rfl⟩ ⟨t', rfl⟩
    simp only [List.cons_append, lcpLen, List.length_cons, if_true]
    omega
private lemma iter_root {T : WTree} (hT : T.IsGameTree) (m : ℕ) : T.par^[m] T.root = T.root := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, MINLib.par_root hT]
private lemma chain (T : WTree) (hT : T.IsGameTree) (img : ℕ → List ℕ)
    (hpre : ∀ v ∈ T.V, v ≠ T.root → img (T.par v) <+: img v)
    (hlen : ∀ v ∈ T.V, v ≠ T.root → ((img v).length : ℝ) - (img (T.par v)).length ≤ T.len v) :
    ∀ (n : ℕ) (v : ℕ), v ∈ T.V →
      img (T.par^[n] v) <+: img v ∧
      ((img v).length : ℝ) - (img (T.par^[n] v)).length ≤ ∑ u ∈ T.pathVerts v (T.par^[n] v), T.len u := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id, MINLib.pathVerts_self hT, Finset.sum_empty, sub_self, le_refl,
      and_true]
    exact List.prefix_refl _
  | succ n ih =>
    intro v hv
    set w := T.par^[n + 1] v with hw
    have hw' : w = T.par^[n] (T.par v) := by rw [hw, Function.iterate_succ_apply]
    by_cases hvw : v = w
    · rw [← hvw, MINLib.pathVerts_self hT, Finset.sum_empty, sub_self]
      exact ⟨List.prefix_refl _, le_refl _⟩
    have hvr : v ≠ T.root := by
      rintro rfl; apply hvw; rw [hw, iter_root hT]
    have hpv := MINLib.par_mem hT hv
    obtain ⟨ih1, ih2⟩ := ih (T.par v) hpv
    rw [← hw'] at ih1 ih2
    have hdesc : T.Desc v w := ⟨n + 1, hw.symm⟩
    rw [MINLib.pathVerts_insert hT hv hdesc hvw]
    have hnot : v ∉ T.pathVerts (T.par v) w := by
      intro h
      rw [MINLib.mem_pathVerts] at h
      have := MINLib.desc_antisymm hT hpv h.2.1 (MINLib.desc_par v)
      have h2 := MINLib.depthFn_par hT hv hvr
      rw [this] at h2; omega
    rw [Finset.sum_insert hnot]
    refine ⟨ih1.trans (hpre v hv hvr), ?_⟩
    have := hlen v hv hvr
    linarith
theorem embed_dist (T : WTree) (hT : T.IsGameTree) (img : ℕ → List ℕ)
    (hpre : ∀ v ∈ T.V, v ≠ T.root → img (T.par v) <+: img v)
    (hlen : ∀ v ∈ T.V, v ≠ T.root → ((img v).length : ℝ) - (img (T.par v)).length ≤ T.len v)
    {a b : ℕ} (ha : a ∈ T.V) (hb : b ∈ T.V) :
    (rdist (img a) (img b) : ℝ) ≤ tdist T a b := by
  set C := T.V.filter (fun u => T.Desc a u ∧ T.Desc b u) with hC
  have hCne : C.Nonempty := ⟨T.root, Finset.mem_filter.2
    ⟨MINLib.root_mem hT, MINLib.desc_root hT ha, MINLib.desc_root hT hb⟩⟩
  obtain ⟨w, hwC, hwmax⟩ := Finset.exists_max_image C (MINLib.depthFn T) hCne
  obtain ⟨hwV, ⟨na, hna⟩, ⟨nb, hnb⟩⟩ := Finset.mem_filter.1 hwC
  obtain ⟨pa1, pa2⟩ := chain T hT img hpre hlen na a ha
  obtain ⟨pb1, pb2⟩ := chain T hT img hpre hlen nb b hb
  rw [hna] at pa1 pa2
  rw [hnb] at pb1 pb2
  have hl := lcpLen_ge pa1 pb1
  have hwa := pa1.length_le
  have hwb := pb1.length_le
  have hN : rdist (img a) (img b) + 2 * (img w).length ≤ (img a).length + (img b).length := by
    unfold rdist; omega
  have hR : (rdist (img a) (img b) : ℝ) ≤
      (((img a).length : ℝ) - (img w).length) + (((img b).length : ℝ) - (img w).length) := by
    have : ((rdist (img a) (img b) + 2 * (img w).length : ℕ) : ℝ) ≤
        (((img a).length + (img b).length : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  refine hR.trans ?_
  have hmemC : ∀ u ∈ T.V, T.Desc a u → T.Desc b u → T.Desc u w → u = w := by
    intro u hu h1 h2 h3
    by_contra hne
    have hlt := MINLib.desc_dep_lt hT hu h3 hne
    have hle := hwmax u (Finset.mem_filter.2 ⟨hu, h1, h2⟩)
    omega
  have hsub : ∀ {x : ℕ} {u : ℕ}, u ∈ T.pathVerts x w → u ∈ T.V.erase T.root := by
    intro x u hu
    rw [MINLib.mem_pathVerts] at hu
    refine Finset.mem_erase.2 ⟨?_, hu.1⟩
    rintro rfl
    obtain ⟨m, hm⟩ := hu.2.2.1
    rw [iter_root hT] at hm
    exact hu.2.2.2 hm
  have hdisj : Disjoint (T.pathVerts a w) (T.pathVerts b w) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [MINLib.mem_pathVerts] at h1 h2
    exact h1.2.2.2 (hmemC u h1.1 h1.2.1 h2.2.1 h1.2.2.1)
  have hf : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u *
      |(if T.Desc a u then (1 : ℝ) else 0) - (if T.Desc b u then 1 else 0)| := by
    intro u hu
    obtain ⟨hur, huV⟩ := Finset.mem_erase.1 hu
    exact mul_nonneg (MINLib.len_pos hT huV hur).le (abs_nonneg _)
  unfold tdist
  calc (((img a).length : ℝ) - (img w).length) + (((img b).length : ℝ) - (img w).length)
      ≤ ∑ u ∈ T.pathVerts a w, T.len u + ∑ u ∈ T.pathVerts b w, T.len u := add_le_add pa2 pb2
    _ = ∑ u ∈ T.pathVerts a w ∪ T.pathVerts b w, T.len u *
          |(if T.Desc a u then (1 : ℝ) else 0) - (if T.Desc b u then 1 else 0)| := by
        rw [Finset.sum_union hdisj]
        congr 1
        · apply Finset.sum_congr rfl
          intro u hu
          have hu' := (MINLib.mem_pathVerts).1 hu
          have hnb : ¬ T.Desc b u := fun h => hu'.2.2.2 (hmemC u hu'.1 hu'.2.1 h hu'.2.2.1)
          rw [if_pos hu'.2.1, if_neg hnb]; norm_num
        · apply Finset.sum_congr rfl
          intro u hu
          have hu' := (MINLib.mem_pathVerts).1 hu
          have hna : ¬ T.Desc a u := fun h => hu'.2.2.2 (hmemC u hu'.1 h hu'.2.1 hu'.2.2.1)
          rw [if_neg hna, if_pos hu'.2.1]; norm_num
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          rcases Finset.mem_union.1 hu with h | h
          · exact hsub h
          · exact hsub h
        · intro u hu _; exact hf u hu
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {st : St k}
theorem recsOf_of {es : List Event} {recs : List StepRecord} (h : ctmRun S es = some recs) :
    recsOf S es = recs := by simp [recsOf, h]
theorem gst_of {es : List Event} {recs : List StepRecord} (h : ctmRun S es = some recs) :
    gst S es = finalState k recs := by simp [gst, recsOf_of h]
theorem inv_game (hWF : WellFormedCTM S) (hI : Inv S T st) :
    (Tc S st).IsGameTree ∧ (Tc S st).IsIntConfig k (xc S st) := by
  obtain ⟨recs, h, -⟩ := hI.run
  obtain ⟨-, h1, h2, -⟩ := hWF _ _ h
  simp only [Tc, xc, gst_of h]; exact ⟨h1, h2⟩
theorem init_depth (D : ℝ) (hD : 0 ≤ D) : (initState k).tree.DepthLE D := by
  intro v hv
  have : (initState k).tree.pathVerts v (initState k).tree.root = ∅ := by
    ext w
    simp only [WTree.pathVerts, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨h1, -, -, h2⟩; exact h2 (Finset.mem_singleton.1 h1)
  simp [WTree.distRoot, WTree.dist, this, hD]
theorem inv_cost {F : ℝ → ℝ} (hS : MaintainsCost S F) (hI : Inv S T st) :
    0 ≤ cost S st ∧ cost S st ≤ F T.depth ∧ playCost (recsOf S st.C.es) ≠ ⊤ ∧ 0 ≤ F T.depth := by
  obtain ⟨recs, h, hd⟩ := hI.run
  obtain ⟨h1, h2⟩ := hS.2 T.depth st.C.es recs h (init_depth _ (Nat.cast_nonneg _)) hd
  have hne : playCost recs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine ⟨ENNReal.toReal_nonneg, ?_, by rw [recsOf_of h]; exact hne, h2⟩
  unfold cost; rw [recsOf_of h]
  exact (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 h1 |>.trans
    (by rw [ENNReal.toReal_ofReal h2])
theorem cost_snoc {es : List Event} {recs : List StepRecord} {e : Event} {r : StepRecord}
    (h : ctmRun S (es ++ [e]) = some (recs ++ [r])) (hfin : playCost (recs ++ [r]) ≠ ⊤)
    (h0 : recsOf S es = recs) :
    (playCost (recsOf S (es ++ [e]))).toReal = (playCost (recsOf S es)).toReal + r.cost.toReal := by
  rw [recsOf_of h, h0, playCost_snoc] at *
  exact ENNReal.toReal_add (ne_top_of_le_ne_top hfin le_self_add)
    (ne_top_of_le_ne_top hfin le_add_self)
theorem ter_unique (hI : Inv S T st) {u w : ℕ} (hu : u ∈ (Tc S st).leaves)
    (hw : w ∈ (Tc S st).leaves) {a : List ℕ} (hua : st.C.ter u <+: a) (hwa : st.C.ter w <+: a) :
    u = w := by
  by_contra hne
  rcases pre_total hua hwa with h | h
  · exact hI.ter_inc u hu w hw hne h
  · exact hI.ter_inc w hw u hu (Ne.symm hne) h
theorem stuck_pos {r : Fin k} (hst : ¬ Free st r) : st.K.pos r = st.C.img (st.C.tgt r) := by
  unfold Free at hst; push Not at hst; exact hst.1
theorem stuck_mined (hWF : WellFormedCTM S) (hI : Inv S T st) {r : Fin k} (hst : ¬ Free st r) :
    Mined st.K (st.C.img (st.C.tgt r)) := by
  have hp := stuck_pos hst
  unfold Free CanR1 at hst; push Not at hst
  have hu := hI.tgt_leaf r
  by_cases hter : st.C.ter (st.C.tgt r) <+: st.K.pos r
  · intro i hi; rw [← hp] at hi ⊢
    by_contra hn; exact hst.2 i hi hn hter
  · have huV : st.C.tgt r ∈ (Tc S st).V := leaves_subset hu
    by_contra hnm
    obtain ⟨w, hw, hwb⟩ := hI.TER _ (hI.img_vis _ huV) hnm
    have := ter_unique hI hw hu (hwb.trans (hI.img_ter _ hu)) (List.prefix_refl _)
    subst this; exact hter (hp ▸ hwb)
theorem alpha (hI : Inv S T st) {u : ℕ} (hu : u ∈ (Tc S st).leaves) (hm : Mined st.K (st.C.img u))
    {b : List ℕ} (hb : b ∈ st.K.vis) (hbu : b <+: st.C.img u) : Mined st.K b := by
  by_contra hnm
  obtain ⟨w, hw, hwb⟩ := hI.TER b hb hnm
  have hwu := ter_unique hI hw hu ((hwb.trans hbu).trans (hI.img_ter u hu)) (List.prefix_refl _)
  subst hwu
  have : b = st.C.img w := pre_eq_of_len hbu
    (((hI.img_ter w hw).trans hwb).length_le)
  exact hnm (this ▸ hm)
theorem beta (hI : Inv S T st) {u : ℕ} (hu : u ∈ (Tc S st).leaves) (hm : Mined st.K (st.C.img u))
    {b : List ℕ} (hb : b ∈ st.K.vis) (hnm : ¬ Mined st.K b) {r' : Fin k}
    (hbr : b <+: st.K.pos r') (hter : st.C.ter (st.C.tgt r') <+: st.K.pos r')
    (htu : st.C.tgt r' = u) : Committed st u r' := by
  refine ⟨htu, htu ▸ hter, ?_⟩
  intro heq; exact hnm (alpha hI hu hm hb (heq ▸ hbr))
theorem gamma (hI : Inv S T st) {u : ℕ} (hu : u ∈ (Tc S st).leaves) (hm : Mined st.K (st.C.img u))
    {b : List ℕ} (hb : b ∈ st.K.vis) (hnm : ¬ Mined st.K b) (hub : st.C.ter u <+: b) :
    ∃ r', Committed st u r' ∧ b <+: st.K.pos r' := by
  obtain ⟨r', h1, h2⟩ := hI.NA b hb hnm
  have := ter_unique hI (hI.tgt_leaf r') hu h2 (hub.trans h1)
  exact ⟨r', beta hI hu hm hb hnm h1 h2 this, h1⟩
theorem all_mined_explored (hI : Inv S T st) (h : ∀ b ∈ st.K.vis, Mined st.K b) :
    T.nodes ⊆ st.K.vis := by
  intro a ha
  induction a using List.reverseRecOn with
  | nil => exact hI.root_vis
  | append_singleton a i ih =>
    have ha' : a ∈ T.nodes := T.parent_mem a i ha
    have hav := ih ha'
    apply h a hav
    rw [hI.dg_eq a hav]; exact (ExpTreeLemmas.mem_iff_lt_deg T a i).1 ha
theorem noComm_all_mined (hI : Inv S T st) {u : ℕ} (hu : u ∈ (Tc S st).leaves)
    (hm : Mined st.K (st.C.img u)) (hnc : ∀ r', ¬ Committed st u r')
    (honly : ∀ w ∈ (Tc S st).leaves, w = u) : ∀ b ∈ st.K.vis, Mined st.K b := by
  intro b hb; by_contra hnm
  obtain ⟨w, hw, hwb⟩ := hI.TER b hb hnm
  rw [honly w hw] at hwb
  obtain ⟨r', hc, -⟩ := gamma hI hu hm hb hnm hwb
  exact hnc r' hc
theorem depth_le (T' : WTree) (hT' : T'.IsGameTree) (img ter : ℕ → List ℕ) (vis : Finset (List ℕ))
    (hvis : vis ⊆ T.nodes) (himg : ∀ v ∈ T'.V, img v ∈ vis)
    (hpar : ∀ v ∈ T'.V, v ≠ T'.root → img (T'.par v) <+: img v)
    (hnn : ∀ v ∈ T'.V, 0 ≤ eps T' img v) (hle : ∀ v ∈ T'.V, eps T' img v ≤ 1)
    (hz : ∀ v ∈ T'.V, eps T' img v ≠ 0 → v ∈ T'.leaves ∧ ter v ≠ img v)
    (hter : ∀ u ∈ T'.leaves, ter u ∈ vis) (hit : ∀ u ∈ T'.leaves, img u <+: ter u)
    (htl : ∀ u ∈ T'.leaves, (ter u).length ≤ (img u).length + 1) :
    T'.DepthLE (T.depth : ℝ) := by
  intro v hv
  have hlenu : ∀ u ∈ T'.pathVerts v T'.root, T'.len u =
      (((img u).length : ℝ) - (img (T'.par u)).length) + eps T' img u := by
    intro u hu
    have hur : u ≠ T'.root := ((mem_pathVerts_root hT').1 hu).2.2
    unfold eps; rw [if_neg hur]; ring
  have hsum : T'.distRoot v = (((img v).length : ℝ) - (img T'.root).length) +
      ∑ u ∈ T'.pathVerts v T'.root, eps T' img u := by
    unfold WTree.distRoot WTree.dist
    rw [Finset.sum_congr rfl hlenu, Finset.sum_add_distrib,
      sum_telescope T' hT' (fun u => ((img u).length : ℝ)) v hv]
  have heps : ∑ u ∈ T'.pathVerts v T'.root, eps T' img u =
      ∑ u ∈ T'.pathVerts v T'.root, (if u = v then eps T' img v else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    split_ifs with h
    · rw [h]
    · by_contra hne
      obtain ⟨hu1, hu2, -⟩ := (mem_pathVerts_root hT').1 hu
      have := desc_leaf hT' (hz u hu1 hne).1 hv hu2
      exact h this.symm
  rw [heps, Finset.sum_ite_eq'] at hsum
  have hroot : (0 : ℝ) ≤ (img T'.root).length := Nat.cast_nonneg _
  have hvd : ((img v).length : ℝ) ≤ T.depth := by
    exact_mod_cast ExpTreeLemmas.length_le_depth T (hvis (himg v hv))
  rw [hsum]
  split_ifs with hp
  · by_cases h0 : eps T' img v = 0
    · rw [h0]; linarith
    · obtain ⟨hl, hne⟩ := hz v hv h0
      have h1 := (hit v hl).length_le
      have h2 := htl v hl
      have h3 : (ter v).length ≠ (img v).length := by
        intro h; exact hne ((hit v hl).eq_of_length h.symm).symm
      have h4 : ((ter v).length : ℝ) ≤ T.depth := by
        exact_mod_cast ExpTreeLemmas.length_le_depth T (hvis (hter v hl))
      have h5 : ((ter v).length : ℝ) = (img v).length + 1 := by
        have : (ter v).length = (img v).length + 1 := by omega
        exact_mod_cast this
      have := hle v hv
      linarith
  · linarith
theorem pb (pos : Fin k → List ℕ) (I I' : ℕ → List ℕ) (t s t' s' : Fin k → ℕ)
    (h : ∀ r, I' (t' r) = I (t r) ∨ (t' r = s' r ∧ s r = t r)) (hs : ∀ r, I' (s r) = I (s r)) :
    (∑ r, (rdist (pos r) (I' (t' r)) : ℝ)) + ∑ r, (rdist (I' (t' r)) (I' (s' r)) : ℝ) ≤
      (∑ r, (rdist (pos r) (I (t r)) : ℝ)) + (∑ r, (rdist (I (t r)) (I (s r)) : ℝ)) +
        ∑ r, (rdist (I' (s r)) (I' (s' r)) : ℝ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro r _
  rcases h r with h1 | ⟨h1, h2⟩
  · rw [h1]
    have := rdist_triangle (I (t r)) (I (s r)) (I' (s' r))
    rw [← hs r] at this ⊢
    norm_cast; omega
  · rw [h1, rdist_self, ← h2, hs r]
    have := rdist_triangle (pos r) (I (s r)) (I' (s' r))
    norm_cast; omega
theorem rm_spec (T' : WTree) (hT' : T'.IsGameTree) (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T'.V)
    (x' : ℕ → ℕ) (hx'V : ∀ v, v ∉ T'.V → x' v = 0) (hx'sum : ∑ v ∈ T'.V, x' v = k) :
    (∀ r, rm T' s x' r ∈ T'.V) ∧ (∀ v, cnt (rm T' s x') v = x' v) ∧
      ∑ r, tdist T' (s r) (rm T' s x' r) ≤ T'.OT (WTree.toReal (cnt s)) (WTree.toReal x') := by
  have hex := rematch T' hT' s hs x' hx'V hx'sum
  unfold rm; rw [dif_pos hex]; exact hex.choose_spec
theorem rm_leaf (T' : WTree) (hT' : T'.IsGameTree) (s : Fin k → ℕ) (hs : ∀ r, s r ∈ T'.V)
    (x' : ℕ → ℕ) (hx' : T'.IsIntConfig k x') (r : Fin k) : rm T' s x' r ∈ T'.leaves := by
  have hV : ∀ v, v ∉ T'.V → x' v = 0 := fun v hv => hx'.1 v (fun h => hv (leaves_subset h))
  have hsum : ∑ v ∈ T'.V, x' v = k := by
    rw [← hx'.2.2]; symm
    apply Finset.sum_subset leaves_subset
    intro v _ hv; exact hx'.1 v hv
  obtain ⟨-, hc, -⟩ := rm_spec T' hT' s hs x' hV hsum
  by_contra hn
  have h1 := hc (rm T' s x' r)
  rw [hx'.1 _ hn] at h1
  unfold cnt at h1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  exact h1 (Finset.mem_univ r) rfl
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
noncomputable section
variable {k : ℕ} (S : CTMStrategy k) (T : ExpTree) (F : ℝ → ℝ)
def StepOK (r : Fin k) (st st' : St k) : Prop :=
  Inv S T st' ∧ st'.K = st.K ∧
  Psi S st' - Psi S st ≤ 3 * (cost S st' - cost S st) +
    k * (((st'.C.img 0).length : ℝ) - (st.C.img 0).length) ∧
  (Free st' r ∨ mu S T F (st.K.pos r) st' < mu S T F (st.K.pos r) st)
def Slotted (st : St k) (r : Fin k) : Prop :=
  st.C.slot r = st.C.tgt r ∧ ∀ r', st.C.tgt r' = st.C.tgt r → st.C.slot r' = st.C.tgt r
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators
open Classical
theorem lex5 {a b c d e a' b' c' d' e' : ℕ}
    (h : a' < a ∨ (a' = a ∧ (b' < b ∨ (b' = b ∧ (c' < c ∨ (c' = c ∧ (d' < d ∨ (d' = d ∧ e' < e)))))))) :
    (toLex (a', toLex (b', toLex (c', toLex (d', e')))) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) <
      toLex (a, toLex (b, toLex (c, toLex (d, e)))) := by
  simp only [Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨rfl, h | ⟨rfl, h | ⟨rfl, h | ⟨rfl, h⟩⟩⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, Or.inl h⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩⟩
theorem cnt_swap {k : ℕ} (s : Fin k → ℕ) (r r' : Fin k) (v : ℕ) :
    cnt (s ∘ Equiv.swap r r') v = cnt s v := by
  unfold cnt
  apply Finset.card_bij' (fun x _ => Equiv.swap r r' x) (fun x _ => Equiv.swap r r' x)
  · intro x hx; simpa using hx
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hx ⊢
    rw [Equiv.swap_apply_self]; exact hx
  · intro x _; simp
  · intro x _; simp
theorem sum_update_two {k : ℕ} {g g' : Fin k → ℝ} {r r' : Fin k} (hne : r ≠ r')
    (h : ∀ x, x ≠ r → x ≠ r' → g' x = g x) :
    ∑ x, g' x = ∑ x, g x + (g' r - g r) + (g' r' - g r') := by
  have : ∑ x, (g' x - g x) = (g' r - g r) + (g' r' - g r') := by
    rw [← Finset.sum_pair hne (f := fun x => g' x - g x)]
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [h x hx.1 hx.2, sub_self]
  rw [Finset.sum_sub_distrib] at this; linarith
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {st : St k}
theorem sum_update_one {g g' : Fin k → ℝ} (r : Fin k) (h : ∀ r', r' ≠ r → g' r' = g r') :
    ∑ r', g' r' = ∑ r', g r' + (g' r - g r) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ g (Finset.mem_univ r),
    Finset.sum_congr rfl (fun r' hr' => h r' (Finset.ne_of_mem_erase hr'))]
  ring
theorem move_ok (hI : Inv S T st) {N : ℕ} (hP : POT S N st) {r : Fin k} (hf : Free st r) :
    (match chooseMove st r with
      | none => st.K.pos r ≠ []
      | some j => st.K.pos r ++ [j] ∈ T.nodes) ∧
    Inv S T (applyEntry st (r, chooseMove st r,
      T.deg (moveTarget (st.K.pos r) (chooseMove st r)))) ∧
    POT S (N + 1) (applyEntry st (r, chooseMove st r,
      T.deg (moveTarget (st.K.pos r) (chooseMove st r)))) := by
  set a := st.K.pos r with ha
  set t := st.C.img (st.C.tgt r) with ht
  have hu := hI.tgt_leaf r
  have hta : ∀ b, st.C.ter (st.C.tgt r) <+: b → t <+: b := fun b hb => (hI.img_ter _ hu).trans hb
  have htvis : t ∈ st.K.vis := hI.img_vis _ (leaves_subset hu)
  have key : ∀ (mv : Move) (b : List ℕ), b = moveTarget a mv → b ∈ T.nodes →
      (∀ c, c <+: b → c ∈ insert b st.K.vis) →
      (b ∈ st.K.vis ∨ (∃ i, b = a ++ [i])) →
      (∀ b' ∈ insert b st.K.vis, ¬ Mined ⟨Function.update st.K.pos r b, insert b st.K.vis,
          Function.update st.K.dg b (T.deg b)⟩ b' →
        ∃ u ∈ (Tc S st).leaves, st.C.ter u <+: b') →
      (∀ b' ∈ insert b st.K.vis, ¬ Mined ⟨Function.update st.K.pos r b, insert b st.K.vis,
          Function.update st.K.dg b (T.deg b)⟩ b' →
        ∃ r', b' <+: Function.update st.K.pos r b r' ∧
          st.C.ter (st.C.tgt r') <+: Function.update st.K.pos r b r') →
      Inv S T (applyEntry st (r, mv, T.deg b)) := by
    intro mv b hb hbT hpre _ hTER hNA
    subst hb
    exact { run := hI.run, root0 := hI.root0
            vis_sub := by
              intro c hc
              rcases Finset.mem_insert.1 hc with rfl | hc
              · exact hbT
              · exact hI.vis_sub hc
            root_vis := Finset.mem_insert_of_mem hI.root_vis
            vis_pre := by
              intro c hc d hd
              rcases Finset.mem_insert.1 hc with rfl | hc
              · exact hpre d hd
              · exact Finset.mem_insert_of_mem (hI.vis_pre c hc d hd)
            dg_eq := by
              intro c hc
              show Function.update st.K.dg (moveTarget a mv) (T.deg (moveTarget a mv)) c = T.deg c
              by_cases hcb : c = moveTarget a mv
              · rw [hcb, Function.update_self]
              · rw [Function.update_of_ne hcb]
                exact hI.dg_eq c ((Finset.mem_insert.1 hc).resolve_left hcb)
            pos_vis := by
              intro r'
              show Function.update st.K.pos r (moveTarget a mv) r' ∈ insert (moveTarget a mv) st.K.vis
              by_cases hr : r' = r
              · subst hr; rw [Function.update_self]; exact Finset.mem_insert_self _ _
              · rw [Function.update_of_ne hr]; exact Finset.mem_insert_of_mem (hI.pos_vis r')
            img_vis := fun v hv => Finset.mem_insert_of_mem (hI.img_vis v hv)
            img_par := hI.img_par, eps_nn := hI.eps_nn, eps_le := hI.eps_le
            eps_zero := hI.eps_zero
            ter_vis := fun u hu => Finset.mem_insert_of_mem (hI.ter_vis u hu)
            img_ter := hI.img_ter, ter_len := hI.ter_len, ter_inc := hI.ter_inc
            TER := hTER, NA := hNA
            tgt_leaf := hI.tgt_leaf, slot_leaf := hI.slot_leaf, cnt_slot := hI.cnt_slot }
  have hpsi : ∀ b : List ℕ, Psi S ⟨⟨Function.update st.K.pos r b, insert b st.K.vis,
      Function.update st.K.dg b (T.deg b)⟩, st.C⟩ = Psi S st + ((rdist b t : ℝ) - rdist a t) := by
    intro b
    have : Phi ⟨⟨Function.update st.K.pos r b, insert b st.K.vis,
        Function.update st.K.dg b (T.deg b)⟩, st.C⟩ = Phi st + ((rdist b t : ℝ) - rdist a t) := by
      unfold Phi
      rw [sum_update_one (g := fun r' => (rdist (st.K.pos r') (st.C.img (st.C.tgt r')) : ℝ)) r
        (fun r' hr' => by simp only; rw [Function.update_of_ne hr'])]
      simp only [Function.update_self]; rfl
    unfold Psi; rw [this]; unfold Pd Qp; ring
  have hmono : ∀ b : List ℕ, (∀ c ∈ st.K.vis, Function.update st.K.dg b (T.deg b) c = st.K.dg c) →
      ∀ c ∈ st.K.vis, ¬ Mined ⟨Function.update st.K.pos r b, insert b st.K.vis,
        Function.update st.K.dg b (T.deg b)⟩ c → ¬ Mined st.K c := by
    intro b hdg c hc hnm hm; apply hnm; intro i hi
    show c ++ [i] ∈ insert b st.K.vis
    have hi' : i < st.K.dg c := by rw [← hdg c hc]; exact hi
    exact Finset.mem_insert_of_mem (hm i hi')
  by_cases h : ∃ i, i < st.K.dg a ∧ a ++ [i] ∉ st.K.vis ∧ st.C.ter (st.C.tgt r) <+: a
  · 
    have hcm : chooseMove st r = some (Nat.find h) := by unfold chooseMove; rw [dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    set i₀ := Nat.find h
    set b := a ++ [i₀] with hb
    have hbT : b ∈ T.nodes := by
      rw [hb, ExpTreeLemmas.mem_iff_lt_deg, ← hI.dg_eq a (hI.pos_vis r)]; exact h1
    have hdg : ∀ c ∈ st.K.vis, Function.update st.K.dg b (T.deg b) c = st.K.dg c := by
      intro c hc; rw [Function.update_of_ne]; rintro rfl; exact h2 hc
    rw [hcm]
    refine ⟨hbT, ?_, ?_⟩
    · apply key (some i₀) b rfl hbT
      · intro c hc
        rcases pre_snoc hc with hc | rfl
        · exact Finset.mem_insert_of_mem (hI.vis_pre a (hI.pos_vis r) c hc)
        · exact Finset.mem_insert_self _ _
      · exact Or.inr ⟨i₀, rfl⟩
      · intro b' hb' hnm
        rcases Finset.mem_insert.1 hb' with rfl | hb'
        · exact ⟨_, hu, h3.trans (List.prefix_append _ _)⟩
        · exact hI.TER b' hb' (hmono b hdg b' hb' hnm)
      · intro b' hb' hnm
        rcases Finset.mem_insert.1 hb' with rfl | hb'
        · refine ⟨r, ?_, ?_⟩
          · show b <+: Function.update st.K.pos r b r
            rw [Function.update_self]
          · show st.C.ter (st.C.tgt r) <+: Function.update st.K.pos r b r
            rw [Function.update_self]; exact h3.trans (List.prefix_append _ _)
        · obtain ⟨r', h4, h5⟩ := hI.NA b' hb' (hmono b hdg b' hb' hnm)
          by_cases hr : r' = r
          · subst hr
            exact ⟨r', by rw [Function.update_self]; exact h4.trans (List.prefix_append _ _),
              by rw [Function.update_self]; exact h5.trans (List.prefix_append _ _)⟩
          · exact ⟨r', by rw [Function.update_of_ne hr]; exact h4,
              by rw [Function.update_of_ne hr]; exact h5⟩
    · unfold POT at hP ⊢
      have hrd : rdist b t = rdist a t + 1 := rdist_child_of_prefix (hta a h3) i₀
      have hcard : (insert b st.K.vis).card = st.K.vis.card + 1 := Finset.card_insert_of_notMem h2
      have := hpsi b
      show ((N + 1 : ℕ) : ℝ) + Psi S ⟨⟨Function.update st.K.pos r b, insert b st.K.vis,
        Function.update st.K.dg b (T.deg b)⟩, st.C⟩ ≤ 2 * (((insert b st.K.vis).card : ℕ) - 1) +
        3 * cost S st + k * (st.C.img 0).length
      rw [this, hcard, hrd]; push_cast; linarith
  · 
    have hne : a ≠ t := by
      rcases hf with hf | hf
      · exact hf
      · exact absurd hf h
    have hgen : ∀ (mv : Move) (b : List ℕ), b = moveTarget a mv → b ∈ st.K.vis →
        rdist b t + 1 = rdist a t →
        (∀ b' ∈ st.K.vis, ¬ Mined st.K b' → b' <+: a → st.C.ter (st.C.tgt r) <+: a →
          b' <+: b ∧ st.C.ter (st.C.tgt r) <+: b) →
        Inv S T (applyEntry st (r, mv, T.deg b)) ∧ POT S (N + 1) (applyEntry st (r, mv, T.deg b)) := by
      intro mv b hbm hbv hrd hwit
      have hdg : ∀ c ∈ st.K.vis, Function.update st.K.dg b (T.deg b) c = st.K.dg c := by
        intro c hc
        by_cases hcb : c = b
        · rw [hcb, Function.update_self, hI.dg_eq b hbv]
        · rw [Function.update_of_ne hcb]
      have hins : insert b st.K.vis = st.K.vis := Finset.insert_eq_of_mem hbv
      refine ⟨?_, ?_⟩
      · apply key mv b hbm (hI.vis_sub hbv)
        · intro c hc; exact Finset.mem_insert_of_mem (hI.vis_pre b hbv c hc)
        · exact Or.inl hbv
        · intro b' hb' hnm
          rw [hins] at hb'
          exact hI.TER b' hb' (hmono b hdg b' hb' hnm)
        · intro b' hb' hnm
          rw [hins] at hb'
          have hnm' := hmono b hdg b' hb' hnm
          obtain ⟨r', h4, h5⟩ := hI.NA b' hb' hnm'
          by_cases hr : r' = r
          · subst hr
            obtain ⟨h6, h7⟩ := hwit b' hb' hnm' h4 h5
            exact ⟨r', by rw [Function.update_self]; exact h6,
              by rw [Function.update_self]; exact h7⟩
          · exact ⟨r', by rw [Function.update_of_ne hr]; exact h4,
              by rw [Function.update_of_ne hr]; exact h5⟩
      · unfold POT at hP ⊢
        subst hbm
        have := hpsi (moveTarget a mv)
        show ((N + 1 : ℕ) : ℝ) + Psi S ⟨⟨Function.update st.K.pos r (moveTarget a mv),
          insert (moveTarget a mv) st.K.vis,
          Function.update st.K.dg (moveTarget a mv) (T.deg (moveTarget a mv))⟩, st.C⟩ ≤
          2 * (((insert (moveTarget a mv) st.K.vis).card : ℕ) - 1) +
          3 * cost S st + k * (st.C.img 0).length
        rw [this, hins]
        have : (rdist (moveTarget a mv) t : ℝ) = rdist a t - 1 := by
          rw [← hrd]; push_cast; ring
        rw [this]; push_cast; linarith
    by_cases hat : a <+: t
    · have hcm : chooseMove st r = some (t.getD a.length 0) := by
        unfold chooseMove; rw [dif_neg h, if_pos hat]
      obtain ⟨hbt, hrd⟩ := step_down hat hne
      have hbv : a ++ [t.getD a.length 0] ∈ st.K.vis := hI.vis_pre t htvis _ hbt
      rw [hcm]
      refine ⟨hI.vis_sub hbv, hgen _ _ rfl hbv hrd ?_⟩
      intro b' _ _ h4 h5
      exact ⟨h4.trans (List.prefix_append _ _), h5.trans (List.prefix_append _ _)⟩
    · have hcm : chooseMove st r = none := by
        unfold chooseMove; rw [dif_neg h, if_neg hat]
      obtain ⟨hne0, hrd⟩ := step_up hat
      have hbv : a.dropLast ∈ st.K.vis :=
        hI.vis_pre a (hI.pos_vis r) _ (List.dropLast_prefix a)
      rw [hcm]
      refine ⟨hne0, hgen _ _ rfl hbv hrd ?_⟩
      intro b' hb' hnm h4 h5
      have hma : Mined st.K a := by
        intro i hi; by_contra hn; exact h ⟨i, hi, hn, h5⟩
      have hb'a : b' ≠ a := by rintro rfl; exact hnm hma
      refine ⟨pre_dropLast h4 hb'a, pre_dropLast h5 ?_⟩
      intro hta'
      obtain ⟨w, hw, hwb⟩ := hI.TER b' hb' hnm
      have := ter_unique hI hw hu (hwb.trans h4) h5
      subst this
      exact hb'a (pre_eq_of_len h4 (by rw [← hta']; exact hwb.length_le))
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {F : ℝ → ℝ} {st : St k} {r : Fin k}
theorem psi_eq (st : St k) : Psi S st = (∑ x, ((rdist (st.K.pos x) (st.C.img (st.C.tgt x)) : ℝ) +
    (rdist (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) : ℝ))) + Qp S st := by
  unfold Psi Phi Pd; rw [Finset.sum_add_distrib]
theorem witness_ne (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r) {b : List ℕ}
    (hb : b ∈ st.K.vis) (hnm : ¬ Mined st.K b) (hbr : b <+: st.K.pos r) : False := by
  have hm := stuck_mined hS.1 hI hst
  rw [stuck_pos hst] at hbr
  exact hnm (alpha hI (hI.tgt_leaf r) hm hb hbr)
theorem case_retarget (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (h1 : st.C.slot r ≠ st.C.tgt r) :
    StepOK S T F r st ⟨st.K, { st.C with tgt := Function.update st.C.tgt r (st.C.slot r) }⟩ := by
  set st' : St k := ⟨st.K, { st.C with tgt := Function.update st.C.tgt r (st.C.slot r) }⟩ with hst'
  refine ⟨{ hI with NA := ?_, tgt_leaf := ?_ }, rfl, ?_, Or.inr ?_⟩
  · intro b hb hnm
    obtain ⟨r', hb1, hb2⟩ := hI.NA b hb hnm
    by_cases hr : r' = r
    · rw [hr] at hb1; exact (witness_ne hS hI hst hb hnm hb1).elim
    · refine ⟨r', hb1, ?_⟩
      show st.C.ter (Function.update st.C.tgt r (st.C.slot r) r') <+: st.K.pos r'
      rw [Function.update_of_ne hr]; exact hb2
  · intro r'
    show Function.update st.C.tgt r (st.C.slot r) r' ∈ (Tc S st).leaves
    by_cases hr : r' = r
    · subst hr; rw [Function.update_self]; exact hI.slot_leaf r'
    · rw [Function.update_of_ne hr]; exact hI.tgt_leaf r'
  · rw [psi_eq, psi_eq]
    have hQ : Qp S st' = Qp S st := rfl
    rw [hQ]
    rw [sum_update_one (g := fun x => ((rdist (st.K.pos x) (st.C.img (st.C.tgt x)) : ℝ) +
      (rdist (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) : ℝ))) r (fun x hx => by
        show ((rdist (st.K.pos x) (st.C.img (Function.update st.C.tgt r (st.C.slot r) x)) : ℝ) +
          (rdist (st.C.img (Function.update st.C.tgt r (st.C.slot r) x)) (st.C.img (st.C.slot x)) : ℝ)) = _
        rw [Function.update_of_ne hx])]
    show _ + (((rdist (st.K.pos r) (st.C.img (Function.update st.C.tgt r (st.C.slot r) r)) : ℝ) +
      (rdist (st.C.img (Function.update st.C.tgt r (st.C.slot r) r)) (st.C.img (st.C.slot r)) : ℝ)) -
      _) + _ - _ ≤ _
    rw [Function.update_self, rdist_self]
    have := rdist_triangle (st.K.pos r) (st.C.img (st.C.tgt r)) (st.C.img (st.C.slot r))
    have h' : ((rdist (st.K.pos r) (st.C.img (st.C.slot r)) : ℕ) : ℝ) ≤
        (rdist (st.K.pos r) (st.C.img (st.C.tgt r)) : ℝ) +
        (rdist (st.C.img (st.C.tgt r)) (st.C.img (st.C.slot r)) : ℝ) := by exact_mod_cast this
    have hc : cost S st' = cost S st := rfl
    rw [hc]; push_cast; nlinarith
  · unfold mu
    apply lex5
    refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨r, by simp [h1], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      show st.C.slot r = Function.update st.C.tgt r (st.C.slot r) r
      rw [Function.update_self]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hxr : x = r
      · subst hxr; exact absurd (by show st.C.slot x = Function.update st.C.tgt x (st.C.slot x) x
                                    rw [Function.update_self]) hx
      · have : Function.update st.C.tgt r (st.C.slot r) x = st.C.tgt x := Function.update_of_ne hxr _ _
        exact this ▸ hx
theorem case_swap (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (h1 : st.C.slot r = st.C.tgt r)
    (h : ∃ r', st.C.tgt r' = st.C.tgt r ∧ st.C.slot r' ≠ st.C.tgt r) :
    StepOK S T F r st ⟨st.K, { st.C with
      slot := Function.update (Function.update st.C.slot r (st.C.slot h.choose)) h.choose
        (st.C.tgt r)
      tgt := Function.update st.C.tgt r (st.C.slot h.choose) }⟩ := by
  set r' := h.choose with hr'
  obtain ⟨hr't, hr's⟩ := h.choose_spec
  rw [← hr'] at hr't hr's
  set u := st.C.tgt r with hu
  set w := st.C.slot r' with hw
  have hne : r ≠ r' := by intro he; apply hr's; rw [hw, ← he, h1]
  set sl := Function.update (Function.update st.C.slot r w) r' u with hsl
  set tg := Function.update st.C.tgt r w with htg
  have hsl_eq : sl = st.C.slot ∘ Equiv.swap r r' := by
    funext x
    simp only [Function.comp]
    by_cases hx : x = r'
    · subst hx; rw [hsl, Function.update_self, Equiv.swap_apply_right, h1]
    · rw [hsl, Function.update_of_ne hx]
      by_cases hxr : x = r
      · subst hxr; rw [Function.update_self, Equiv.swap_apply_left]
      · rw [Function.update_of_ne hxr, Equiv.swap_apply_of_ne_of_ne hxr hx]
  have sl_r : sl r = w := by rw [hsl, Function.update_of_ne hne, Function.update_self]
  have sl_r' : sl r' = u := by rw [hsl, Function.update_self]
  have sl_x : ∀ x, x ≠ r → x ≠ r' → sl x = st.C.slot x := by
    intro x h1x h2x; rw [hsl, Function.update_of_ne h2x, Function.update_of_ne h1x]
  have tg_r : tg r = w := by rw [htg, Function.update_self]
  have tg_x : ∀ x, x ≠ r → tg x = st.C.tgt x := fun x hx => by rw [htg, Function.update_of_ne hx]
  have tg_r' : tg r' = u := by rw [tg_x r' (Ne.symm hne), hr't]
  set st' : St k := ⟨st.K, { st.C with slot := sl, tgt := tg }⟩ with hst'
  refine ⟨{ hI with NA := ?_, tgt_leaf := ?_, slot_leaf := ?_, cnt_slot := ?_ }, rfl, ?_, Or.inr ?_⟩
  · intro b hb hnm
    obtain ⟨r'', hb1, hb2⟩ := hI.NA b hb hnm
    by_cases hr : r'' = r
    · rw [hr] at hb1; exact (witness_ne hS hI hst hb hnm hb1).elim
    · refine ⟨r'', hb1, ?_⟩
      show st.C.ter (tg r'') <+: st.K.pos r''
      rw [tg_x r'' hr]; exact hb2
  · intro x
    show tg x ∈ (Tc S st).leaves
    by_cases hx : x = r
    · subst hx; rw [tg_r]; exact hI.slot_leaf r'
    · rw [tg_x x hx]; exact hI.tgt_leaf x
  · intro x
    show sl x ∈ (Tc S st).leaves
    rw [hsl_eq]; exact hI.slot_leaf _
  · intro v
    show cnt sl v = xc S st v
    rw [hsl_eq, cnt_swap]; exact hI.cnt_slot v
  · rw [psi_eq, psi_eq]
    have hQ : Qp S st' = Qp S st := rfl
    have hc : cost S st' = cost S st := rfl
    rw [hQ, hc]
    rw [sum_update_two (g := fun x => ((rdist (st.K.pos x) (st.C.img (st.C.tgt x)) : ℝ) +
      (rdist (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) : ℝ))) hne (fun x hx1 hx2 => by
        show ((rdist (st.K.pos x) (st.C.img (tg x)) : ℝ) + (rdist (st.C.img (tg x)) (st.C.img (sl x)) : ℝ)) = _
        rw [tg_x x hx1, sl_x x hx1 hx2])]
    have e1 : st'.C.tgt r = w := tg_r
    have e2 : st'.C.slot r = w := sl_r
    have e3 : st'.C.tgt r' = u := tg_r'
    have e4 : st'.C.slot r' = u := sl_r'
    have e5 : st'.C.img = st.C.img := rfl
    have e6 : st'.K = st.K := rfl
    rw [e1, e2, e3, e4, e5, e6]
    rw [h1, hr't, rdist_self, rdist_self]
    have := rdist_triangle (st.K.pos r) (st.C.img u) (st.C.img w)
    have h' : ((rdist (st.K.pos r) (st.C.img w) : ℕ) : ℝ) ≤
        (rdist (st.K.pos r) (st.C.img u) : ℝ) + (rdist (st.C.img u) (st.C.img w) : ℝ) := by
      exact_mod_cast this
    push_cast; nlinarith
  · unfold mu
    apply lex5
    refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨r', by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hr't]; exact hr's, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      show sl r' = tg r'
      rw [sl_r', tg_r']
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      change sl x ≠ tg x at hx
      by_cases hxr : x = r
      · subst hxr; exact absurd (by rw [sl_r, tg_r]) hx
      by_cases hxr' : x = r'
      · subst hxr'; exact absurd (by rw [sl_r', tg_r']) hx
      rw [sl_x x hxr hxr', tg_x x hxr] at hx; exact hx
theorem case_shrink (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (hsl : Slotted st r) (hhome : st.C.ter (st.C.tgt r) = st.C.img (st.C.tgt r))
    (hc : (Jset st (st.C.tgt r)).card = 1) :
    StepOK S T F r st ⟨st.K, { st.C with
      ter := Function.update st.C.ter (st.C.tgt r)
        (st.C.img (st.C.tgt r) ++ [(Jset st (st.C.tgt r)).sum id]) }⟩ := by
  set u := st.C.tgt r with hu
  have huL := hI.tgt_leaf r
  have hm := stuck_mined hS.1 hI hst
  have hp := stuck_pos hst
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 hc
  have hj : (Jset st u).sum id = j0 := by rw [hj0, Finset.sum_singleton]; rfl
  set j := (Jset st u).sum id with hjdef
  have hbr : ∀ r1, Committed st u r1 → st.C.img u ++ [j] <+: st.K.pos r1 := by
    intro r1 hc1
    have hmem : branchIdx st u r1 ∈ Jset st u :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1⟩)
    rw [hj0, Finset.mem_singleton] at hmem
    rw [hj, ← hmem]
    have h1 : st.C.img u <+: st.K.pos r1 := hhome ▸ hc1.2.1
    exact pre_child h1 (Ne.symm hc1.2.2)
  have hex : ∃ r1, Committed st u r1 := by
    have : j0 ∈ Jset st u := by rw [hj0]; exact Finset.mem_singleton_self _
    obtain ⟨r1, hr1, -⟩ := Finset.mem_image.1 this
    exact ⟨r1, (Finset.mem_filter.1 hr1).2⟩
  set ter' := Function.update st.C.ter u (st.C.img u ++ [j]) with hter'
  have t_u : ter' u = st.C.img u ++ [j] := by rw [hter', Function.update_self]
  have t_x : ∀ x, x ≠ u → ter' x = st.C.ter x := fun x hx => by rw [hter', Function.update_of_ne hx]
  have hneu : st.C.img u ++ [j] ≠ st.C.img u := by
    intro h; have := congrArg List.length h; simp at this
  set st' : St k := ⟨st.K, { st.C with ter := ter' }⟩ with hst'
  refine ⟨{ hI with eps_zero := ?_, ter_vis := ?_, img_ter := ?_, ter_len := ?_, ter_inc := ?_, TER := ?_, NA := ?_ }, rfl, ?_, Or.inr ?_⟩
  · intro v hv he
    obtain ⟨h1, h2⟩ := hI.eps_zero v hv he
    refine ⟨h1, ?_⟩
    show ter' v ≠ st.C.img v
    by_cases hvu : v = u
    · rw [hvu, t_u]; exact hneu
    · rw [t_x v hvu]; exact h2
  · intro x hx
    show ter' x ∈ st.K.vis
    by_cases hxu : x = u
    · rw [hxu, t_u]; obtain ⟨r1, hc1⟩ := hex
      exact hI.vis_pre _ (hI.pos_vis r1) _ (hbr r1 hc1)
    · rw [t_x x hxu]; exact hI.ter_vis x hx
  · intro x hx
    show st.C.img x <+: ter' x
    by_cases hxu : x = u
    · rw [hxu, t_u]; exact List.prefix_append _ _
    · rw [t_x x hxu]; exact hI.img_ter x hx
  · intro x hx
    show (ter' x).length ≤ (st.C.img x).length + 1
    by_cases hxu : x = u
    · rw [hxu, t_u]; simp
    · rw [t_x x hxu]; exact hI.ter_len x hx
  · intro a ha b hb hab
    show ¬ ter' a <+: ter' b
    by_cases hau : a = u
    · subst hau
      rw [t_u, t_x b (Ne.symm hab)]
      intro h
      exact hI.ter_inc _ ha b hb hab (hhome ▸ (List.prefix_append _ _).trans h)
    · by_cases hbu : b = u
      · subst hbu
        rw [t_u, t_x a hau]
        intro h
        rcases pre_snoc h with h | h
        · exact hI.ter_inc a ha _ hb hab (by rw [hhome]; exact h)
        · exact hI.ter_inc _ hb a ha (Ne.symm hab) (by rw [h, hhome]; exact List.prefix_append _ _)
      · rw [t_x a hau, t_x b hbu]; exact hI.ter_inc a ha b hb hab
  · intro b hb hnm
    obtain ⟨w, hw, hwb⟩ := hI.TER b hb hnm
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨r1, hc1, hbr1⟩ := gamma hI huL hm hb hnm hwb
      refine ⟨st.C.tgt r, huL, ?_⟩
      show ter' (st.C.tgt r) <+: b
      rw [t_u]
      have hub : st.C.img (st.C.tgt r) <+: b := hhome ▸ hwb
      have hne : b ≠ st.C.img (st.C.tgt r) := by rintro rfl; exact hnm hm
      have hlt : (st.C.img (st.C.tgt r)).length < b.length := by
        rcases lt_or_eq_of_le hub.length_le with h | h
        · exact h
        · exact absurd (hub.eq_of_length h).symm hne
      exact List.prefix_of_prefix_length_le (hbr r1 hc1) hbr1 (by simp; omega)
    · exact ⟨w, hw, by show ter' w <+: b; rw [t_x w hwu]; exact hwb⟩
  · intro b hb hnm
    obtain ⟨r'', hb1, hb2⟩ := hI.NA b hb hnm
    refine ⟨r'', hb1, ?_⟩
    show ter' (st.C.tgt r'') <+: st.K.pos r''
    by_cases htu : st.C.tgt r'' = u
    · rw [htu, t_u]
      exact hbr r'' (beta hI huL hm hb hnm hb1 hb2 htu)
    · rw [t_x _ htu]; exact hb2
  · have h1 : Psi S st' = Psi S st := rfl
    have h2 : cost S st' = cost S st := rfl
    have h3 : st'.C.img = st.C.img := rfl
    rw [h1, h2, h3]; simp
  · unfold mu
    apply lex5
    left
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter]; exact ⟨huL, hhome, hp.symm⟩
      · simp only [Finset.mem_filter, not_and]
        intro _ h; exact absurd (by rw [← t_u]; exact h) hneu
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      obtain ⟨hx1, hx2, hx3⟩ := hx
      have hxu : x ≠ u := by
        rintro rfl; exact hneu (t_u ▸ hx2)
      exact ⟨hx1, by rw [← t_x x hxu]; exact hx2, hx3⟩
theorem case_imgmove (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (hsl : Slotted st r) (hnh : st.C.ter (st.C.tgt r) ≠ st.C.img (st.C.tgt r))
    (hcm : ∃ r', Committed st (st.C.tgt r) r')
    (hre : st.C.tgt r = (gst S st.C.es).tree.root ∨
      1 ≤ eps (gst S st.C.es).tree st.C.img (st.C.tgt r)) :
    StepOK S T F r st ⟨st.K, { st.C with
      img := Function.update st.C.img (st.C.tgt r) (st.C.ter (st.C.tgt r)) }⟩ := by
  set u := st.C.tgt r with hu
  have huL := hI.tgt_leaf r
  have hp := stuck_pos hst
  have hg := (inv_game hS.1 hI).1
  set Tr := Tc S st with hTr
  have huV : u ∈ Tr.V := leaves_subset huL
  have hit := hI.img_ter u huL
  have hlen : (st.C.ter u).length = (st.C.img u).length + 1 := by
    have h1 := hit.length_le; have h2 := hI.ter_len u huL
    rcases lt_or_eq_of_le h1 with h | h
    · omega
    · exact absurd (hit.eq_of_length h).symm hnh
  have hrd1 : rdist (st.C.img u) (st.C.ter u) = 1 := by rw [rdist_of_prefix hit, hlen]; omega
  set img' := Function.update st.C.img u (st.C.ter u) with himg'
  have i_u : img' u = st.C.ter u := by rw [himg', Function.update_self]
  have i_x : ∀ x, x ≠ u → img' x = st.C.img x := fun x hx => by rw [himg', Function.update_of_ne hx]
  have par_ne : ∀ v ∈ Tr.V, v ≠ u → Tr.par v ≠ u := by
    intro v hv hvu h
    have : v ∈ Tr.children u := mem_children.2 ⟨hv, hvu, h⟩
    rw [(mem_leaves.1 huL).2] at this; simp at this
  have par_u : u ≠ Tr.root → Tr.par u ≠ u := by
    intro hur h; have := depthFn_par hg huV hur; rw [h] at this; omega
  have eps_x : ∀ v ∈ Tr.V, v ≠ u → eps Tr img' v = eps Tr st.C.img v := by
    intro v hv hvu
    unfold eps
    split_ifs with hvr
    · rfl
    · rw [i_x v hvu, i_x _ (par_ne v hv hvu)]
  have eps_u : eps Tr img' u = 0 := by
    unfold eps
    split_ifs with hur
    · rfl
    · have h1 : 1 ≤ eps Tr st.C.img u := hre.resolve_left hur
      have h2 := hI.eps_le u huV
      unfold eps at h1 h2; rw [if_neg hur] at h1 h2
      rw [i_u, i_x _ (par_u hur)]
      have : ((st.C.ter u).length : ℝ) = (st.C.img u).length + 1 := by exact_mod_cast hlen
      rw [this]; linarith
  set st' : St k := ⟨st.K, { st.C with img := img' }⟩ with hst'
  refine ⟨{ hI with img_vis := ?_, img_par := ?_, eps_nn := ?_, eps_le := ?_, eps_zero := ?_, img_ter := ?_, ter_len := ?_ }, rfl, ?_, Or.inl ?_⟩
  · intro v hv
    show img' v ∈ st.K.vis
    by_cases hvu : v = u
    · rw [hvu, i_u]; exact hI.ter_vis u huL
    · rw [i_x v hvu]; exact hI.img_vis v hv
  · intro v hv hvr
    show img' (Tr.par v) <+: img' v
    by_cases hvu : v = u
    · rw [hvu, i_u, i_x _ (par_u (hvu ▸ hvr))]
      exact (hI.img_par u huV (hvu ▸ hvr)).trans hit
    · rw [i_x v hvu, i_x _ (par_ne v hv hvu)]; exact hI.img_par v hv hvr
  · intro v hv
    show 0 ≤ eps Tr img' v
    by_cases hvu : v = u
    · rw [hvu, eps_u]
    · rw [eps_x v hv hvu]; exact hI.eps_nn v hv
  · intro v hv
    show eps Tr img' v ≤ 1
    by_cases hvu : v = u
    · rw [hvu, eps_u]; norm_num
    · rw [eps_x v hv hvu]; exact hI.eps_le v hv
  · intro v hv he
    change eps Tr img' v ≠ 0 at he
    by_cases hvu : v = u
    · rw [hvu, eps_u] at he; exact absurd rfl he
    · rw [eps_x v hv hvu] at he
      obtain ⟨h1, h2⟩ := hI.eps_zero v hv he
      exact ⟨h1, by show st.C.ter v ≠ img' v; rw [i_x v hvu]; exact h2⟩
  · intro x hx
    show img' x <+: st.C.ter x
    by_cases hxu : x = u
    · rw [hxu, i_u]
    · rw [i_x x hxu]; exact hI.img_ter x hx
  · intro x hx
    show (st.C.ter x).length ≤ (img' x).length + 1
    by_cases hxu : x = u
    · rw [hxu, i_u]; omega
    · rw [i_x x hxu]; exact hI.ter_len x hx
  · 
    rw [psi_eq, psi_eq]
    have hcost : cost S st' = cost S st := rfl
    rw [hcost, sub_self, mul_zero, zero_add]
    have hK : st'.K = st.K := rfl
    have hC1 : st'.C.tgt = st.C.tgt := rfl
    have hC2 : st'.C.slot = st.C.slot := rfl
    have hC3 : st'.C.img = img' := rfl
    rw [hK, hC1, hC2, hC3]
    have hper : ∀ x, ((rdist (st.K.pos x) (img' (st.C.tgt x)) : ℝ) +
        (rdist (img' (st.C.tgt x)) (img' (st.C.slot x)) : ℝ)) -
        ((rdist (st.K.pos x) (st.C.img (st.C.tgt x)) : ℝ) +
        (rdist (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) : ℝ)) ≤
        (if st.C.slot x = u then 1 else 0) - (if Committed st u x then 2 else 0) := by
      intro x
      by_cases hsx : st.C.slot x = u
      · rw [if_pos hsx, hsx, i_u]
        by_cases htx : st.C.tgt x = u
        · rw [htx, i_u, rdist_self, rdist_self]
          by_cases hcx : Committed st u x
          · rw [if_pos hcx]
            have h1 := rdist_of_prefix hcx.2.1
            have h2 := rdist_of_prefix (hit.trans hcx.2.1)
            rw [rdist_comm] at h1 h2
            rw [h1, h2]
            have := (hit.trans hcx.2.1).length_le
            have h3 : (st.K.pos x).length - (st.C.img u).length =
                (st.K.pos x).length - (st.C.ter u).length + 1 := by
              have := hcx.2.1.length_le; omega
            rw [h3]; push_cast; ring_nf; norm_num
          · rw [if_neg hcx]
            have := rdist_triangle (st.K.pos x) (st.C.img u) (st.C.ter u)
            rw [hrd1] at this
            have h' : ((rdist (st.K.pos x) (st.C.ter u) : ℕ) : ℝ) ≤
                (rdist (st.K.pos x) (st.C.img u) : ℝ) + 1 := by exact_mod_cast this
            push_cast; linarith
        · have hncx : ¬ Committed st u x := fun hc => htx hc.1
          rw [if_neg hncx, i_x _ htx]
          have := rdist_triangle (st.C.img (st.C.tgt x)) (st.C.img u) (st.C.ter u)
          rw [hrd1] at this
          have h' : ((rdist (st.C.img (st.C.tgt x)) (st.C.ter u) : ℕ) : ℝ) ≤
              (rdist (st.C.img (st.C.tgt x)) (st.C.img u) : ℝ) + 1 := by exact_mod_cast this
          push_cast; linarith
      · have htx : st.C.tgt x ≠ u := fun h => hsx (hsl.2 x h)
        have hncx : ¬ Committed st u x := fun hc => htx hc.1
        rw [if_neg hsx, if_neg hncx, i_x _ htx, i_x _ hsx]; simp
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hper x)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_boole] at hsum
    obtain ⟨r1, hr1⟩ := hcm
    have h2 : (2 : ℝ) ≤ ∑ x, (if Committed st u x then (2 : ℝ) else 0) := by
      have := Finset.single_le_sum (f := fun x => if Committed st u x then (2 : ℝ) else 0)
        (fun x _ => by positivity) (Finset.mem_univ r1)
      simp only [if_pos hr1] at this; exact this
    have hcntu : ((Finset.univ.filter (fun x => st.C.slot x = u)).card : ℝ) = xc S st u := by
      have := hI.cnt_slot u; unfold cnt at this; exact_mod_cast this
    rw [hcntu] at hsum
    have hxk : (xc S st u : ℝ) ≤ k := by
      rw [← hcntu]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hQ : Qp S st' - Qp S st = (eps Tr img' u - eps Tr st.C.img u) * (xc S st u : ℝ) := by
      unfold Qp
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single u]
      · show eps Tr img' u * _ - eps Tr st.C.img u * _ = _; ring
      · intro b hb hbu
        show eps Tr img' b * _ - eps Tr st.C.img b * _ = 0
        rw [eps_x b (leaves_subset hb) hbu]; ring
      · intro h; exact absurd huL h
    by_cases hur : u = Tr.root
    · have hu0 : u = 0 := hur.trans hI.root0
      have heu : eps Tr st.C.img u = 0 := by unfold eps; rw [if_pos hur]
      rw [eps_u, heu] at hQ
      have : img' 0 = st.C.ter u := by rw [← hu0, i_u]
      rw [this, ← hu0, hlen]
      push_cast; nlinarith
    · have heu : eps Tr st.C.img u = 1 := le_antisymm (hI.eps_le u huV) (hre.resolve_left hur)
      rw [eps_u, heu] at hQ
      have hu0 : (0 : ℕ) ≠ u := fun h => hur (h ▸ hI.root0.symm)
      rw [i_x 0 hu0]
      push_cast; nlinarith
  · refine Or.inl ?_
    show st.K.pos r ≠ img' (st.C.tgt r)
    rw [i_u, hp]; exact Ne.symm hnh
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open MeasureTheory Classical
noncomputable section
theorem OT_triangle (T : WTree) (hlen : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u)
    (a b c : ℕ → ℝ) : T.OT a c ≤ T.OT a b + T.OT b c := by
  unfold WTree.OT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hlen u hu)
  exact abs_sub_le _ _ _
theorem OT_comm (T : WTree) (a b : ℕ → ℝ) : T.OT a b = T.OT b a := by
  unfold WTree.OT
  apply Finset.sum_congr rfl
  intro u _
  rw [abs_sub_comm]
private theorem OT_self (T : WTree) (a : ℕ → ℝ) : T.OT a a = 0 := by
  unfold WTree.OT; simp
private theorem OT_nonneg (T : WTree) (hlen : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u)
    (a b : ℕ → ℝ) : 0 ≤ T.OT a b := by
  unfold WTree.OT
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (hlen u hu) (abs_nonneg _))
theorem transferCost_ge (T : WTree) (hlen : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u)
    (x : ℕ → ℕ) (zs : List (ℕ → ℕ)) :
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (responseEnd x zs))) ≤
      T.transferCost x zs := by
  induction zs generalizing x with
  | nil => simp [responseEnd, OT_self, WTree.transferCost]
  | cons z zs ih =>
    have hend : responseEnd x (z :: zs) = responseEnd z zs := by
      unfold responseEnd
      cases zs with
      | nil => simp
      | cons z' zs' =>
        simp only [List.getLast?_cons_cons]
        cases hh : (z' :: zs').getLast? with
        | none => simp at hh
        | some a => rfl
    rw [hend, WTree.transferCost]
    calc ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (responseEnd z zs)))
        ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal z) +
            T.OT (WTree.toReal z) (WTree.toReal (responseEnd z zs))) :=
          ENNReal.ofReal_le_ofReal (OT_triangle T hlen _ _ _)
      _ ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal z)) +
            ENNReal.ofReal (T.OT (WTree.toReal z) (WTree.toReal (responseEnd z zs))) :=
          ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr; exact ih z
private theorem elongAt_mass (T : WTree) (l : ℕ) (s : ℝ) (y : ℕ → ℝ) (u : ℕ) :
    (T.elongAt l s).mass y u = T.mass y u := rfl
private theorem elongAt_len (T : WTree) (l : ℕ) (s : ℝ) (u : ℕ) :
    (T.elongAt l s).len u = if u = l then T.len l + s else T.len u := by
  simp only [WTree.elongAt, WTree.setLen, Function.update_apply]
theorem OT_le_elongAt (T : WTree) (hlen : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u)
    (l : ℕ) {s : ℝ} (hs : 0 ≤ s) (y y' : ℕ → ℝ) :
    T.OT y y' ≤ (T.elongAt l s).OT y y' := by
  unfold WTree.OT
  show _ ≤ ∑ u ∈ T.V.erase T.root, (T.elongAt l s).len u * |T.mass y u - T.mass y' u|
  apply Finset.sum_le_sum
  intro u _
  rw [elongAt_len]
  split_ifs with h
  · subst h
    have := abs_nonneg (T.mass y u - T.mass y' u)
    nlinarith
  · exact le_rfl
private theorem OT_elongAt_ge_l (T : WTree) (hlen : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u)
    (l : ℕ) (hl : l ∈ T.V.erase T.root) {s : ℝ} (hs : 0 ≤ s) (y y' : ℕ → ℝ) :
    (T.len l + s) * |T.mass y l - T.mass y' l| ≤ (T.elongAt l s).OT y y' := by
  unfold WTree.OT
  show _ ≤ ∑ u ∈ T.V.erase T.root, (T.elongAt l s).len u * |T.mass y u - T.mass y' u|
  have hnn : ∀ u ∈ T.V.erase T.root, 0 ≤ (T.elongAt l s).len u * |T.mass y u - T.mass y' u| := by
    intro u hu
    rw [elongAt_len]
    split_ifs with h
    · subst h; exact mul_nonneg (by linarith [hlen u hu]) (abs_nonneg _)
    · exact mul_nonneg (hlen u hu) (abs_nonneg _)
  have := Finset.single_le_sum hnn hl
  rw [elongAt_len, if_pos rfl] at this
  exact this
private theorem elongAt_zero_OT (T : WTree) (l : ℕ) (y y' : ℕ → ℝ) :
    (T.elongAt l 0).OT y y' = T.OT y y' := by
  unfold WTree.OT
  show ∑ u ∈ T.V.erase T.root, (T.elongAt l 0).len u * |T.mass y u - T.mass y' u| = _
  apply Finset.sum_congr rfl
  intro u _
  rw [elongAt_len]
  split_ifs with h
  · subst h; simp
  · rfl
private theorem variation_ge_two (T : WTree) (l : ℕ) {τ s : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ)
    (z : ℝ → ℕ → ℝ) :
    ENNReal.ofReal ((T.elongAt l 0).OT (z 0) (z s)) +
      ENNReal.ofReal ((T.elongAt l s).OT (z s) (z τ)) ≤ T.variation l τ z := by
  unfold WTree.variation
  let p : Fin 3 → ℝ := ![0, s, τ]
  have hp : Monotone p ∧ p 0 = 0 ∧ p (Fin.last 2) = τ := by
    refine ⟨?_, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p, Fin.le_def] <;> linarith
  refine le_trans ?_ (le_iSup_of_le 2 (le_iSup_of_le p (le_iSup_of_le hp le_rfl)))
  rw [Fin.sum_univ_two]
  simp [p]
private theorem variation_ge_one (T : WTree) (l : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (z : ℝ → ℕ → ℝ) :
    ENNReal.ofReal ((T.elongAt l 0).OT (z 0) (z τ)) ≤ T.variation l τ z := by
  unfold WTree.variation
  let p : Fin 2 → ℝ := ![0, τ]
  have hp : Monotone p ∧ p 0 = 0 ∧ p (Fin.last 1) = τ := by
    refine ⟨?_, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p, Fin.le_def]
  refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le p (le_iSup_of_le hp le_rfl)))
  simp [p]
private theorem service_ge (T : WTree) (l : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ → ℕ → ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s ∈ Set.Ico 0 τ, c ≤ (z s l : ℝ)) :
    ENNReal.ofReal (c * τ) ≤ ∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (WTree.toReal (z s) l) := by
  calc ENNReal.ofReal (c * τ) = ∫⁻ _s in Set.Ico 0 τ, ENNReal.ofReal c := by
        rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_mul hc, sub_zero]
    _ ≤ ∫⁻ s in Set.Ico 0 τ, ENNReal.ofReal (WTree.toReal (z s) l) := by
        apply setLIntegral_mono' measurableSet_Ico
        intro s hs
        exact ENNReal.ofReal_le_ofReal (h s hs)
    _ ≤ _ := lintegral_mono_set Set.Ico_subset_Icc_self
private theorem hlen_of (T : WTree) (hT : T.IsGameTree) : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u := by
  intro u hu
  rw [Finset.mem_erase] at hu
  exact (MINLib.len_pos hT hu.2 hu.1).le
section Elong
variable (T : WTree) (hT : T.IsGameTree) {k : ℕ} (l : ℕ) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (x : ℕ → ℕ) (hx : T.IsIntConfig k x) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ → ℕ → ℕ)
  (hz : ∀ s ∈ Set.Icc 0 τ, (T.elongAt l s).IsIntConfig k (z s))
  (hzm : ∀ v, Measurable (fun s : ℝ => (z s v : ℝ)))
include hT hl hlr hx hτ hz hzm
theorem elong_cost_ge_OT :
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z τ))) ≤
      ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
        T.elongCost l τ (fun s => WTree.toReal (z s)) := by
  have hlen := hlen_of T hT
  have hv := variation_ge_one T l hτ (fun s => WTree.toReal (z s))
  rw [elongAt_zero_OT] at hv
  calc ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z τ)))
      ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0)) +
          T.OT (WTree.toReal (z 0)) (WTree.toReal (z τ))) :=
        ENNReal.ofReal_le_ofReal (OT_triangle T hlen _ _ _)
    _ ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
          ENNReal.ofReal (T.OT (WTree.toReal (z 0)) (WTree.toReal (z τ))) := ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        unfold WTree.elongCost
        exact le_trans hv le_add_self
theorem elong_cost_ge_OT_add (hτl : τ ≤ T.len l) :
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z τ)) + τ * (z τ l : ℝ)) ≤
      2 * (ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
        T.elongCost l τ (fun s => WTree.toReal (z s))) := by
  have hlen := hlen_of T hT
  have he1 := elong_cost_ge_OT T hT l hl hlr x hx hτ z hz hzm
  set C := ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
        T.elongCost l τ (fun s => WTree.toReal (z s)) with hC
  have hserv : ENNReal.ofReal (τ * (z τ l : ℝ)) ≤ C := by
    rcases eq_or_lt_of_le hτ with h0 | hpos
    · subst h0; simp
    have hex : ∃ n : ℕ, ∃ s ∈ Set.Ico 0 τ, z s l = n := ⟨z 0 l, 0, ⟨le_rfl, hpos⟩, rfl⟩
    set m := Nat.find hex with hm
    obtain ⟨s0, hs0, hzs0⟩ := Nat.find_spec hex
    have hmin : ∀ s ∈ Set.Ico 0 τ, (m : ℝ) ≤ (z s l : ℝ) := by
      intro s hs
      exact_mod_cast Nat.find_min' hex ⟨s, hs, rfl⟩
    have hS := service_ge T l hτ z (Nat.cast_nonneg m) hmin
    have hV := variation_ge_two T l hs0.1 hs0.2.le (fun s => WTree.toReal (z s))
    have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, MINLib.leaves_subset hl⟩
    have hOT := OT_elongAt_ge_l T hlen l hlV hs0.1 (WTree.toReal (z s0)) (WTree.toReal (z τ))
    rw [MINLib.mass_leaf hT _ hl, MINLib.mass_leaf hT _ hl] at hOT
    simp only [WTree.toReal] at hOT
    rw [hzs0] at hOT
    have hlpos : 0 ≤ T.len l := hlen l hlV
    have key : τ * (z τ l : ℝ) ≤ (m : ℝ) * τ + (T.len l + s0) * |(m : ℝ) - (z τ l : ℝ)| := by
      have h1 : τ * ((z τ l : ℝ) - m) ≤ (T.len l + s0) * |(m : ℝ) - (z τ l : ℝ)| := by
        rw [abs_sub_comm]
        have := le_abs_self ((z τ l : ℝ) - m)
        have hτ' : τ ≤ T.len l + s0 := by linarith [hs0.1]
        have hab : 0 ≤ |(z τ l : ℝ) - m| := abs_nonneg _
        nlinarith
      linarith
    have hOT0 : 0 ≤ (T.elongAt l 0).OT (WTree.toReal (z 0)) (WTree.toReal (z s0)) := by
      rw [elongAt_zero_OT]; exact OT_nonneg T hlen _ _
    calc ENNReal.ofReal (τ * (z τ l : ℝ))
        ≤ ENNReal.ofReal ((m : ℝ) * τ) + ENNReal.ofReal ((T.elongAt l s0).OT
            (WTree.toReal (z s0)) (WTree.toReal (z τ))) := by
          refine le_trans (ENNReal.ofReal_le_ofReal (key.trans ?_)) ENNReal.ofReal_add_le
          linarith
      _ ≤ (∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (WTree.toReal (z s) l)) +
            T.variation l τ (fun s => WTree.toReal (z s)) := by
          gcongr
          exact le_trans le_add_self hV
      _ ≤ C := by rw [hC]; unfold WTree.elongCost; exact le_add_self
  calc ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z τ)) + τ * (z τ l : ℝ))
      ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z τ))) +
          ENNReal.ofReal (τ * (z τ l : ℝ)) := ENNReal.ofReal_add_le
    _ ≤ C + C := add_le_add he1 hserv
    _ = 2 * C := (two_mul C).symm
theorem elong_cost_ge_len (hxl : 2 ≤ x l) (hzl : z τ l < 2) :
    ENNReal.ofReal (T.len l) ≤
      ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
        T.elongCost l τ (fun s => WTree.toReal (z s)) := by
  have hlen := hlen_of T hT
  have he1 := elong_cost_ge_OT T hT l hl hlr x hx hτ z hz hzm
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) he1
  have hlV : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, MINLib.leaves_subset hl⟩
  have h := OT_elongAt_ge_l T hlen l hlV le_rfl (WTree.toReal x) (WTree.toReal (z τ))
  rw [elongAt_zero_OT, MINLib.mass_leaf hT _ hl, MINLib.mass_leaf hT _ hl] at h
  simp only [WTree.toReal, add_zero] at h
  have h2 : (2 : ℝ) ≤ x l := by exact_mod_cast hxl
  have h1 : (z τ l : ℝ) ≤ 1 := by
    have : z τ l ≤ 1 := by omega
    exact_mod_cast this
  have hab : 1 ≤ |(x l : ℝ) - (z τ l : ℝ)| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hlpos : 0 ≤ T.len l := hlen l hlV
  nlinarith
theorem elong_cost_ge_two_tau (h2 : ∀ s ∈ Set.Ico 0 τ, 2 ≤ z s l) :
    ENNReal.ofReal (2 * τ) ≤
      ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (z 0))) +
        T.elongCost l τ (fun s => WTree.toReal (z s)) := by
  have hS := service_ge T l hτ z (c := 2) (by norm_num)
    (fun s hs => by exact_mod_cast h2 s hs)
  unfold WTree.elongCost
  exact le_trans hS (le_trans le_self_add le_add_self)
end Elong
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.P32
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section Del
variable {T : WTree} {l : ℕ}
theorem delete_eq_of_not (h : ¬ (T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1)) :
    T.delete l = { T with V := T.V.erase l } := by
  unfold WTree.delete; simp only; rw [dif_neg h]
theorem delete_eq_of (h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1) :
    ∃ c, (T.children (T.par l)).erase l = {c} ∧
      T.delete l = WTree.mk ((T.V.erase l).erase (T.par l)) T.root
        (fun w => if w = c then T.par (T.par l) else T.par w)
        (fun w => if w = c then T.len c + T.len (T.par l) else T.len w) := by
  unfold WTree.delete; simp only; rw [dif_pos h]
  exact ⟨_, (Finset.card_eq_one.mp h.2).choose_spec, rfl⟩
theorem par_ne_self (hT : T.IsGameTree) {v : ℕ} (hv : v ∈ T.V) (hvr : v ≠ T.root) :
    T.par v ≠ v := by
  intro h; have := depthFn_par hT hv hvr; rw [h] at this; omega
theorem l_child (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root) :
    l ∈ T.children (T.par l) :=
  mem_children.2 ⟨leaves_subset hl, fun h => par_ne_self hT (leaves_subset hl) hlr h.symm, rfl⟩
theorem par_ne_leaf (hl : l ∈ T.leaves) {w : ℕ} (hw : w ∈ T.V) (hwl : w ≠ l) : T.par w ≠ l := by
  intro h
  have : w ∈ T.children l := mem_children.2 ⟨hw, hwl, h⟩
  rw [(mem_leaves.1 hl).2] at this; simp at this
theorem rest_nonempty (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
    (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) : ((T.children (T.par l)).erase l).Nonempty := by
  have hlc := l_child hT hl hlr
  have hpV : T.par l ∈ T.V := par_mem hT (leaves_subset hl)
  by_cases hp : T.par l = T.root
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨ℓ, hℓ, hℓl⟩ := hsurv
    have hℓV := leaves_subset hℓ
    by_cases hℓr : ℓ = T.root
    · have : l ∈ T.children ℓ := by rw [hℓr, ← hp]; exact hlc
      rw [(mem_leaves.1 hℓ).2] at this; simp at this
    · rcases desc_eq_or_child hT hℓV (desc_root hT hℓV) with h | ⟨c, hc, hd⟩
      · exact hℓr h
      · have hc' : c ∈ T.children (T.par l) := by rw [hp]; exact hc
        have hcl : c = l := by
          by_contra hcl
          have : c ∈ (T.children (T.par l)).erase l := Finset.mem_erase.2 ⟨hcl, hc'⟩
          rw [hne] at this; simp at this
        subst hcl
        exact hℓl (desc_leaf hT hl hℓV hd)
  · have hpl : T.par l ∉ T.leaves := by
      intro h; rw [(mem_leaves.1 h).2] at hlc; simp at hlc
    have := hT.branching _ hpV hp hpl
    rw [← Finset.card_pos, Finset.card_erase_of_mem hlc]; omega
structure DelStruct (T T' : WTree) (l : ℕ) : Prop where
  game : T'.IsGameTree
  root : T'.root = T.root
  leaves : T'.leaves = T.leaves.erase l
  V_sub : T'.V ⊆ T.V
  phi : ∀ (k : ℕ) (z : ℕ → ℝ), 0 < pexp k → (∀ v, v ∉ T'.leaves → z v = 0) →
    T'.Phi k z = T.Phi k z
  sum2 : ∀ (z1 z2 : ℕ → ℝ) (φ : ℝ → ℝ → ℝ), φ 0 0 = 0 → (∀ v, v ∉ T'.leaves → z1 v = 0) →
    (∀ v, v ∉ T'.leaves → z2 v = 0) →
    ∑ u ∈ T'.V.erase T'.root, T'.len u * φ (T'.mass z1 u) (T'.mass z2 u) =
      ∑ u ∈ T.V.erase T.root, T.len u * φ (T.mass z1 u) (T.mass z2 u)
theorem desc_root_eq (hT : T.IsGameTree) {u : ℕ} (h : T.Desc T.root u) : u = T.root := by
  obtain ⟨n, hn⟩ := h; rw [← hn]; exact Function.iterate_fixed (par_root hT) n
theorem desc_par_of_ne {w u : ℕ} (h : T.Desc w u) (hne : w ≠ u) : T.Desc (T.par w) u := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact absurd hn hne
  | succ n => exact ⟨n, by rw [← Function.iterate_succ_apply]; exact hn⟩
theorem delStruct_nonsupp (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
    (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l)
    (h : ¬ (T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1)) :
    DelStruct T (T.delete l) l := by
  rw [delete_eq_of_not h]
  set T' : WTree := { T with V := T.V.erase l } with hT'
  have hlV := leaves_subset hl
  have hrest := rest_nonempty hT hl hlr hsurv
  have hch : ∀ v, T'.children v = (T.children v).erase l := by
    intro v; ext w
    simp only [hT', WTree.children, Finset.mem_filter, Finset.mem_erase]; tauto
  have hleaves : T'.leaves = T.leaves.erase l := by
    ext v
    rw [mem_leaves, hch]
    show (v ∈ T.V.erase l ∧ (T.children v).erase l = ∅) ↔ v ∈ T.leaves.erase l
    rw [Finset.mem_erase, Finset.mem_erase, mem_leaves]
    constructor
    · rintro ⟨⟨hvl, hv⟩, hc⟩
      refine ⟨hvl, hv, ?_⟩
      rw [Finset.erase_eq_empty_iff] at hc
      rcases hc with hc | hc
      · exact hc
      · exfalso
        have : l ∈ T.children v := by rw [hc]; simp
        have hvp : v = T.par l := ((mem_children.1 this).2.2).symm
        rw [← hvp, hc] at hrest; simp at hrest
    · rintro ⟨hvl, hv, hc⟩
      exact ⟨⟨hvl, hv⟩, by rw [hc]; simp⟩
  have hmass0 : ∀ z : ℕ → ℝ, z l = 0 → ∀ u, T'.mass z u = T.mass z u := by
    intro z hzl u
    show ∑ v ∈ (T.V.erase l).filter (fun v => T.Desc v u), z v = T.mass z u
    rw [Finset.filter_erase]
    unfold WTree.mass
    by_cases hlu : l ∈ T.V.filter (fun v => T.Desc v u)
    · rw [Finset.sum_erase _ hzl]
    · rw [Finset.erase_eq_of_notMem hlu]
  have hsum2 : ∀ (z1 z2 : ℕ → ℝ) (φ : ℝ → ℝ → ℝ), φ 0 0 = 0 → (∀ v, v ∉ T'.leaves → z1 v = 0) →
      (∀ v, v ∉ T'.leaves → z2 v = 0) →
      ∑ u ∈ T'.V.erase T'.root, T'.len u * φ (T'.mass z1 u) (T'.mass z2 u) =
        ∑ u ∈ T.V.erase T.root, T.len u * φ (T.mass z1 u) (T.mass z2 u) := by
    intro z1 z2 φ hφ hz1 hz2
    have hzl1 : z1 l = 0 := hz1 l (by rw [hleaves]; simp)
    have hzl2 : z2 l = 0 := hz2 l (by rw [hleaves]; simp)
    show ∑ u ∈ (T.V.erase l).erase T.root, T.len u * φ (T'.mass z1 u) (T'.mass z2 u) = _
    simp only [hmass0 z1 hzl1, hmass0 z2 hzl2]
    rw [Finset.erase_right_comm, Finset.sum_erase]
    rw [mass_leaf hT _ hl, mass_leaf hT _ hl, hzl1, hzl2, hφ, mul_zero]
  refine ⟨?_, rfl, hleaves, Finset.erase_subset _ _, ?_, hsum2⟩
  swap
  · intro k z hp hz
    have hzl : z l = 0 := hz l (by rw [hleaves]; simp)
    have hmass : ∀ u, T'.mass z u = T.mass z u := by
      intro u
      show ∑ v ∈ (T.V.erase l).filter (fun v => T.Desc v u), z v = T.mass z u
      rw [Finset.filter_erase]
      unfold WTree.mass
      by_cases hlu : l ∈ T.V.filter (fun v => T.Desc v u)
      · rw [Finset.sum_erase _ hzl]
      · rw [Finset.erase_eq_of_notMem hlu]
    unfold WTree.Phi
    show ∑ u ∈ (T.V.erase l).erase T.root, T.len u * T'.mass z u ^ pexp k = _
    simp only [hmass]
    rw [Finset.erase_right_comm, Finset.sum_erase]
    rw [mass_leaf hT _ hl, hzl, Real.zero_rpow hp.ne', mul_zero]
  apply isGameTree_mk
  · show T.root ∈ T.V.erase l; exact Finset.mem_erase.2 ⟨Ne.symm hlr, root_mem hT⟩
  · intro v hv
    have hv' := Finset.mem_erase.1 hv
    exact Finset.mem_erase.2 ⟨par_ne_leaf hl hv'.2 hv'.1, par_mem hT hv'.2⟩
  · show T.par T.root = T.root; exact par_root hT
  · intro v hv; exact ⟨_, iterate_dep_eq_root hT (Finset.mem_erase.1 hv).2⟩
  · intro v hv hvr; exact len_pos hT (Finset.mem_erase.1 hv).2 hvr
  · intro v hv hvr hvl
    have hv' := Finset.mem_erase.1 hv
    rw [hch]
    by_cases hvp : v = T.par l
    · have hpr : T.par l ≠ T.root := hvp ▸ hvr
      have hc1 : ((T.children (T.par l)).erase l).card ≠ 1 := fun h1 => h ⟨hpr, h1⟩
      rw [hvp]
      have := Finset.card_pos.2 hrest
      omega
    · have hln : l ∉ T.children v := by
        intro hm; exact hvp ((mem_children.1 hm).2.2).symm
      rw [Finset.erase_eq_of_notMem hln]
      apply hT.branching v hv'.2 hvr
      intro hvL; apply hvl; rw [hleaves]; exact Finset.mem_erase.2 ⟨hv'.1, hvL⟩
theorem delStruct_supp (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
    (h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1) :
    DelStruct T (T.delete l) l := by
  obtain ⟨c, hc, hdel⟩ := delete_eq_of h
  rw [hdel]
  set p := T.par l with hpdef
  have hlV := leaves_subset hl
  have hpV : p ∈ T.V := par_mem hT hlV
  have hpr : p ≠ T.root := h.1
  have hlc := l_child hT hl hlr
  have hcc : c ∈ T.children p := Finset.mem_of_mem_erase (by rw [hc]; simp)
  have hcl : c ≠ l := Finset.ne_of_mem_erase (by rw [hc]; simp)
  have hcV := child_mem_V hcc
  have hcp : c ≠ p := (mem_children.1 hcc).2.1
  have hpc : T.par c = p := (mem_children.1 hcc).2.2
  have hpl : p ≠ l := fun h' => par_ne_self hT hlV hlr h'
  have hppV : T.par p ∈ T.V := par_mem hT hpV
  have hpp : T.par p ≠ p := par_ne_self hT hpV hpr
  have hppl : T.par p ≠ l := par_ne_leaf hl hpV hpl
  have hchp : ∀ w, w ∈ T.children p ↔ w = l ∨ w = c := by
    intro w; constructor
    · intro hw
      by_cases hwl : w = l
      · exact Or.inl hwl
      · have : w ∈ (T.children p).erase l := Finset.mem_erase.2 ⟨hwl, hw⟩
        rw [hc, Finset.mem_singleton] at this; exact Or.inr this
    · rintro (rfl | rfl)
      · exact hlc
      · exact hcc
  have hcr : c ≠ T.root := child_ne_root hT hcc
  have hcpp : c ≠ T.par p := by
    intro h'
    have h1 := child_dep hT hcc
    have h2 := depthFn_par hT hpV hpr
    rw [← h'] at h2; omega
  set T' : WTree := WTree.mk ((T.V.erase l).erase p) T.root
        (fun w => if w = c then T.par p else T.par w)
        (fun w => if w = c then T.len c + T.len p else T.len w) with hT'
  have hmemV : ∀ w, w ∈ T'.V ↔ w ∈ T.V ∧ w ≠ l ∧ w ≠ p := by
    intro w; show w ∈ (T.V.erase l).erase p ↔ _
    rw [Finset.mem_erase, Finset.mem_erase]; tauto
  have hparc : T'.par c = T.par p := by show (if c = c then _ else _) = _; rw [if_pos rfl]
  have hparw : ∀ w, w ≠ c → T'.par w = T.par w := by
    intro w hw; show (if w = c then _ else _) = _; rw [if_neg hw]
  have hcV' : c ∈ T'.V := (hmemV c).2 ⟨hcV, hcl, hcp⟩
  have hppV' : T.par p ∈ T'.V := (hmemV _).2 ⟨hppV, hppl, hpp⟩
  have hchA : ∀ v ∈ T'.V, v ≠ T.par p → T'.children v = T.children v := by
    intro v hv hvpp
    obtain ⟨hvV, hvl, hvp⟩ := (hmemV v).1 hv
    ext w; rw [mem_children, mem_children, hmemV]
    constructor
    · rintro ⟨⟨hwV, hwl, hwp⟩, hwv, hpw⟩
      by_cases hwc : w = c
      · rw [hwc, hparc] at hpw; exact absurd hpw.symm hvpp
      · rw [hparw w hwc] at hpw; exact ⟨hwV, hwv, hpw⟩
    · rintro ⟨hwV, hwv, hpw⟩
      have hwl : w ≠ l := by intro h'; rw [h'] at hpw; exact hvp hpw.symm
      have hwp : w ≠ p := by intro h'; rw [h'] at hpw; exact hvpp hpw.symm
      have hwc : w ≠ c := by intro h'; rw [h', hpc] at hpw; exact hvp hpw.symm
      exact ⟨⟨hwV, hwl, hwp⟩, hwv, by rw [hparw w hwc]; exact hpw⟩
  have hchB : T'.children (T.par p) = insert c ((T.children (T.par p)).erase p) := by
    ext w; rw [mem_children (T := T'), hmemV, Finset.mem_insert, Finset.mem_erase,
      mem_children (T := T)]
    constructor
    · rintro ⟨⟨hwV, hwl, hwp⟩, hwv, hpw⟩
      by_cases hwc : w = c
      · exact Or.inl hwc
      · rw [hparw w hwc] at hpw; exact Or.inr ⟨hwp, hwV, hwv, hpw⟩
    · rintro (rfl | ⟨hwp, hwV, hwv, hpw⟩)
      · exact ⟨⟨hcV, hcl, hcp⟩, hcpp, hparc⟩
      · have hwl : w ≠ l := by intro h'; rw [h'] at hpw; exact hpp hpw.symm
        have hwc : w ≠ c := by intro h'; rw [h', hpc] at hpw; exact hpp hpw.symm
        exact ⟨⟨hwV, hwl, hwp⟩, hwv, by rw [hparw w hwc]; exact hpw⟩
  have hpchild : p ∈ T.children (T.par p) := mem_children.2 ⟨hpV, Ne.symm hpp, rfl⟩
  have hcnot : c ∉ (T.children (T.par p)).erase p := by
    intro h'; have := (mem_children.1 (Finset.mem_of_mem_erase h')).2.2
    rw [hpc] at this; exact hpp this.symm
  have hcardB : (T'.children (T.par p)).card = (T.children (T.par p)).card := by
    rw [hchB, Finset.card_insert_of_notMem hcnot, Finset.card_erase_of_mem hpchild]
    have := Finset.card_pos.2 ⟨p, hpchild⟩; omega
  have hleaves : T'.leaves = T.leaves.erase l := by
    ext v; rw [mem_leaves (T := T'), hmemV, Finset.mem_erase, mem_leaves (T := T)]
    constructor
    · rintro ⟨⟨hvV, hvl, hvp⟩, hch⟩
      have hv : v ∈ T'.V := (hmemV v).2 ⟨hvV, hvl, hvp⟩
      refine ⟨hvl, hvV, ?_⟩
      by_cases hvpp : v = T.par p
      · rw [hvpp, hchB] at hch; simp at hch
      · rw [← hchA v hv hvpp]; exact hch
    · rintro ⟨hvl, hvV, hch⟩
      have hvp : v ≠ p := by
        intro h'; have := hlc; rw [← hpdef, ← h', hch] at this; simp at this
      have hv : v ∈ T'.V := (hmemV v).2 ⟨hvV, hvl, hvp⟩
      refine ⟨⟨hvV, hvl, hvp⟩, ?_⟩
      by_cases hvpp : v = T.par p
      · rw [hvpp] at hch; rw [hch] at hpchild; simp at hpchild
      · rw [hchA v hv hvpp]; exact hch
  have hparV' : ∀ v ∈ T'.V, T'.par v ∈ T'.V := by
    intro v hv
    obtain ⟨hvV, hvl, hvp⟩ := (hmemV v).1 hv
    by_cases hvc : v = c
    · rw [hvc, hparc]; exact hppV'
    · rw [hparw v hvc]
      refine (hmemV _).2 ⟨par_mem hT hvV, par_ne_leaf hl hvV hvl, ?_⟩
      intro h'
      by_cases hvr : v = T.root
      · rw [hvr, par_root hT] at h'; exact hpr h'.symm
      · have : v ∈ T.children p := mem_children.2 ⟨hvV, fun h'' => hvp h'', h'⟩
        rcases (hchp v).1 this with h1 | h1
        · exact hvl h1
        · exact hvc h1
  have hdesc1 : ∀ n v, T.Desc v (T'.par^[n] v) := by
    intro n
    induction n with
    | zero => intro v; exact desc_refl v
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply]
      refine desc_trans ?_ (ih _)
      by_cases hvc : v = c
      · rw [hvc, hparc]; exact desc_trans ⟨1, hpc⟩ (desc_par p)
      · rw [hparw v hvc]; exact desc_par v
  have hdesc2 : ∀ u ∈ T'.V, ∀ d, ∀ w ∈ T'.V, depthFn T w ≤ d → T.Desc w u → T'.Desc w u := by
    intro u hu d
    induction d with
    | zero =>
      intro w hw hd h
      have hwr : w = T.root := (depthFn_eq_zero hT ((hmemV w).1 hw).1).1 (by omega)
      rw [hwr] at h ⊢
      rw [desc_root_eq hT h]; exact ⟨0, rfl⟩
    | succ d ih =>
      intro w hw hd h
      by_cases hwu : w = u
      · rw [hwu]; exact ⟨0, rfl⟩
      · obtain ⟨hwV, hwl, hwp⟩ := (hmemV w).1 hw
        have hwr : w ≠ T.root := by
          intro hwr; rw [hwr] at h hwu; exact hwu (desc_root_eq hT h).symm
        have h1 := desc_par_of_ne h hwu
        have hdw := depthFn_par hT hwV hwr
        by_cases hwc : w = c
        · rw [hwc, hpc] at h1
          have h2 := desc_par_of_ne h1 (fun h' => ((hmemV u).1 hu).2.2 h'.symm)
          have hdp := depthFn_par hT hpV hpr
          rw [hwc, hpc] at hdw
          rw [hwc] at hd
          obtain ⟨n, hn⟩ := ih (T.par p) hppV' (by omega) h2
          exact ⟨n + 1, by rw [Function.iterate_succ_apply, hwc, hparc]; exact hn⟩
        · have hpw := hparV' w hw
          rw [hparw w hwc] at hpw
          obtain ⟨n, hn⟩ := ih (T.par w) hpw (by omega) h1
          exact ⟨n + 1, by rw [Function.iterate_succ_apply, hparw w hwc]; exact hn⟩
  have hdesc : ∀ w ∈ T'.V, ∀ u ∈ T'.V, T'.Desc w u ↔ T.Desc w u := by
    intro w hw u hu
    constructor
    · rintro ⟨n, rfl⟩; exact hdesc1 n w
    · exact hdesc2 u hu _ w hw le_rfl
  have hmass : ∀ z : ℕ → ℝ, z l = 0 → z p = 0 → ∀ u ∈ T'.V, T'.mass z u = T.mass z u := by
    intro z hzl hzp u hu
    unfold WTree.mass
    have hfil : T'.V.filter (fun w => T'.Desc w u) =
        ((T.V.filter (fun w => T.Desc w u)).erase l).erase p := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hw, hd⟩
        obtain ⟨hwV, hwl, hwp⟩ := (hmemV w).1 hw
        exact ⟨hwp, hwl, hwV, (hdesc w hw u hu).1 hd⟩
      · rintro ⟨hwp, hwl, hwV, hd⟩
        have hw : w ∈ T'.V := (hmemV w).2 ⟨hwV, hwl, hwp⟩
        exact ⟨hw, (hdesc w hw u hu).2 hd⟩
    rw [hfil]
    have e1 : ∑ x ∈ ((T.V.filter (fun w => T.Desc w u)).erase l).erase p, z x =
        ∑ x ∈ (T.V.filter (fun w => T.Desc w u)).erase l, z x := by
      by_cases hpm : p ∈ (T.V.filter (fun w => T.Desc w u)).erase l
      · exact Finset.sum_erase _ hzp
      · rw [Finset.erase_eq_of_notMem hpm]
    rw [e1]
    by_cases hlm : l ∈ T.V.filter (fun w => T.Desc w u)
    · exact Finset.sum_erase _ hzl
    · rw [Finset.erase_eq_of_notMem hlm]
  have hphi : ∀ (k : ℕ) (z : ℕ → ℝ), 0 < pexp k → (∀ v, v ∉ T'.leaves → z v = 0) →
      T'.Phi k z = T.Phi k z := by
    intro k z hp hz
    have hzl : z l = 0 := hz l (by rw [hleaves]; simp)
    have hzp : z p = 0 := hz p (fun h' => by
      have := (mem_leaves.1 h').1; rw [hmemV] at this; exact this.2.2 rfl)
    have hmp : T.mass z p = T.mass z c := by
      rw [mass_eq hT z hpV, hzp, zero_add]
      have : T.children p = {l, c} := by
        ext w; rw [hchp w]; simp
      rw [this, Finset.sum_pair (Ne.symm hcl), mass_leaf hT z hl, hzl, zero_add]
    set F : ℕ → ℝ := fun u => T.len u * T.mass z u ^ pexp k with hF
    have hFl : F l = 0 := by
      simp only [hF]; rw [mass_leaf hT z hl, hzl, Real.zero_rpow hp.ne', mul_zero]
    have hT'sum : T'.Phi k z = ∑ u ∈ T'.V.erase T.root, (F u + if u = c then F p else 0) := by
      unfold WTree.Phi
      show ∑ u ∈ T'.V.erase T.root, T'.len u * T'.mass z u ^ pexp k = _
      apply Finset.sum_congr rfl
      intro u hu
      have huV := Finset.mem_of_mem_erase hu
      rw [hmass z hzl hzp u huV]
      by_cases huc : u = c
      · subst huc
        show (if u = u then T.len u + T.len p else T.len u) * _ = _
        rw [if_pos rfl, if_pos rfl, hF]; simp only; rw [hmp]; ring
      · show (if u = c then T.len c + T.len p else T.len u) * _ = _
        rw [if_neg huc, if_neg huc, add_zero]
    have hcm : c ∈ T'.V.erase T.root := Finset.mem_erase.2 ⟨hcr, hcV'⟩
    rw [hT'sum, Finset.sum_add_distrib, Finset.sum_ite_eq' _ c, if_pos hcm]
    unfold WTree.Phi
    have hlm : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, hlV⟩
    have hpm : p ∈ (T.V.erase T.root).erase l := Finset.mem_erase.2 ⟨hpl, Finset.mem_erase.2 ⟨hpr, hpV⟩⟩
    rw [← Finset.sum_erase_add _ _ hlm, ← Finset.sum_erase_add _ _ hpm]
    have hset : ((T.V.erase T.root).erase l).erase p = T'.V.erase T.root := by
      ext w; rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, hmemV]; tauto
    rw [hset]
    show _ = _ + F p + F l
    rw [hFl]; ring
  have hsum2 : ∀ (z1 z2 : ℕ → ℝ) (φ : ℝ → ℝ → ℝ), φ 0 0 = 0 → (∀ v, v ∉ T'.leaves → z1 v = 0) →
      (∀ v, v ∉ T'.leaves → z2 v = 0) →
      ∑ u ∈ T'.V.erase T'.root, T'.len u * φ (T'.mass z1 u) (T'.mass z2 u) =
        ∑ u ∈ T.V.erase T.root, T.len u * φ (T.mass z1 u) (T.mass z2 u) := by
    intro z1 z2 φ hφ hz1 hz2
    have hzl : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) → z l = 0 :=
      fun z hz => hz l (by rw [hleaves]; simp)
    have hzp : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) → z p = 0 := fun z hz => hz p (fun h' => by
      have := (mem_leaves.1 h').1; rw [hmemV] at this; exact this.2.2 rfl)
    have hmp : ∀ z : ℕ → ℝ, (∀ v, v ∉ T'.leaves → z v = 0) → T.mass z p = T.mass z c := by
      intro z hz
      rw [mass_eq hT z hpV, hzp z hz, zero_add]
      have : T.children p = {l, c} := by
        ext w; rw [hchp w]; simp
      rw [this, Finset.sum_pair (Ne.symm hcl), mass_leaf hT z hl, hzl z hz, zero_add]
    set F : ℕ → ℝ := fun u => T.len u * φ (T.mass z1 u) (T.mass z2 u) with hF
    have hFl : F l = 0 := by
      simp only [hF]
      rw [mass_leaf hT z1 hl, mass_leaf hT z2 hl, hzl z1 hz1, hzl z2 hz2, hφ, mul_zero]
    have hT'sum : ∑ u ∈ T'.V.erase T'.root, T'.len u * φ (T'.mass z1 u) (T'.mass z2 u) =
        ∑ u ∈ T'.V.erase T.root, (F u + if u = c then F p else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      have huV := Finset.mem_of_mem_erase hu
      rw [hmass z1 (hzl z1 hz1) (hzp z1 hz1) u huV, hmass z2 (hzl z2 hz2) (hzp z2 hz2) u huV]
      by_cases huc : u = c
      · subst huc
        show (if u = u then T.len u + T.len p else T.len u) * _ = _
        rw [if_pos rfl, if_pos rfl, hF]; simp only; rw [hmp z1 hz1, hmp z2 hz2]; ring
      · show (if u = c then T.len c + T.len p else T.len u) * _ = _
        rw [if_neg huc, if_neg huc, add_zero]
    have hcm : c ∈ T'.V.erase T.root := Finset.mem_erase.2 ⟨hcr, hcV'⟩
    rw [hT'sum, Finset.sum_add_distrib, Finset.sum_ite_eq' _ c, if_pos hcm]
    have hlm : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, hlV⟩
    have hpm : p ∈ (T.V.erase T.root).erase l :=
      Finset.mem_erase.2 ⟨hpl, Finset.mem_erase.2 ⟨hpr, hpV⟩⟩
    show _ = ∑ u ∈ T.V.erase T.root, F u
    rw [← Finset.sum_erase_add _ _ hlm, ← Finset.sum_erase_add _ _ hpm]
    have hset : ((T.V.erase T.root).erase l).erase p = T'.V.erase T.root := by
      ext w; rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, hmemV]; tauto
    rw [hset, hFl]; ring
  refine ⟨?_, rfl, hleaves, fun w hw => ((hmemV w).1 hw).1, hphi, hsum2⟩
  apply isGameTree_mk
  · exact (hmemV _).2 ⟨root_mem hT, Ne.symm hlr, Ne.symm hpr⟩
  · intro v hv
    obtain ⟨hvV, hvl, hvp⟩ := (hmemV v).1 hv
    by_cases hvc : v = c
    · rw [hvc, hparc]; exact hppV'
    · rw [hparw v hvc]
      refine (hmemV _).2 ⟨par_mem hT hvV, par_ne_leaf hl hvV hvl, ?_⟩
      intro h'
      by_cases hvr : v = T.root
      · rw [hvr, par_root hT] at h'; exact hpr h'.symm
      · have : v ∈ T.children p := mem_children.2 ⟨hvV, fun h'' => hvp h'', h'⟩
        rcases (hchp v).1 this with h1 | h1
        · exact hvl h1
        · exact hvc h1
  · show T'.par T.root = T.root
    rw [hparw _ (Ne.symm hcr)]; exact par_root hT
  · intro v hv
    suffices H : ∀ n, ∀ v ∈ T'.V, depthFn T v ≤ n → ∃ j, T'.par^[j] v = T.root from
      H _ v hv le_rfl
    intro n
    induction n with
    | zero =>
      intro v hv hd
      refine ⟨0, ?_⟩
      exact (depthFn_eq_zero hT ((hmemV v).1 hv).1).1 (by omega)
    | succ n ih =>
      intro v hv hd
      by_cases hvr : v = T.root
      · exact ⟨0, hvr⟩
      · obtain ⟨hvV, hvl, hvp⟩ := (hmemV v).1 hv
        have hpv' : T'.par v ∈ T'.V ∧ depthFn T (T'.par v) ≤ n := by
          by_cases hvc : v = c
          · subst hvc
            refine ⟨by rw [hparc]; exact hppV', ?_⟩
            rw [hparc]
            have h1 := depthFn_par hT hvV hvr
            have h2 := depthFn_par hT hpV hpr
            rw [hpc] at h1; omega
          · rw [hparw v hvc]
            refine ⟨?_, ?_⟩
            · refine (hmemV _).2 ⟨par_mem hT hvV, par_ne_leaf hl hvV hvl, ?_⟩
              intro h'
              have : v ∈ T.children p := mem_children.2 ⟨hvV, fun h'' => hvp h'', h'⟩
              rcases (hchp v).1 this with h1 | h1
              · exact hvl h1
              · exact hvc h1
            · have := depthFn_par hT hvV hvr; omega
        obtain ⟨j, hj⟩ := ih _ hpv'.1 hpv'.2
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
  · intro v hv hvr
    obtain ⟨hvV, hvl, hvp⟩ := (hmemV v).1 hv
    show 0 < (if v = c then T.len c + T.len p else T.len v)
    split_ifs with hvc
    · have := len_pos hT hcV hcr; have := len_pos hT hpV hpr; linarith
    · exact len_pos hT hvV hvr
  · intro v hv hvr hvl'
    by_cases hvpp : v = T.par p
    · rw [hvpp, hcardB]
      have hnl : v ∉ T.leaves := by rw [hvpp]; intro h'; rw [(mem_leaves.1 h').2] at hpchild; simp at hpchild
      have := hT.branching v ((hmemV v).1 hv).1 hvr hnl
      rwa [hvpp] at this
    · rw [hchA v hv hvpp]
      apply hT.branching v ((hmemV v).1 hv).1 hvr
      intro h'; apply hvl'; rw [hleaves]; exact Finset.mem_erase.2 ⟨((hmemV v).1 hv).2.1, h'⟩
theorem delStruct (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
    (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) : DelStruct T (T.delete l) l := by
  by_cases h : T.par l ≠ T.root ∧ ((T.children (T.par l)).erase l).card = 1
  · exact delStruct_supp hT hl hlr h
  · exact delStruct_nonsupp hT hl hlr hsurv h
end Del
end CollectiveTreeExploration.Async.P32


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
theorem del_notMem {T0 : WTree} {u : ℕ} : u ∉ (T0.delete u).V := by
  by_cases h : T0.par u ≠ T0.root ∧ ((T0.children (T0.par u)).erase u).card = 1
  · obtain ⟨c, -, hdel⟩ := P32.delete_eq_of h; rw [hdel]; simp
  · rw [P32.delete_eq_of_not h]; simp
theorem del_eps {T0 : WTree} (hg : T0.IsGameTree) {u : ℕ} (huL : u ∈ T0.leaves) (hur : u ≠ T0.root)
    (img : ℕ → List ℕ) (hpar : ∀ v ∈ T0.V, v ≠ T0.root → img (T0.par v) <+: img v)
    (hz : ∀ v ∈ T0.V, v ∉ T0.leaves → eps T0 img v = 0) :
    ∀ v ∈ (T0.delete u).V, eps (T0.delete u) img v = eps T0 img v ∧
      (v ≠ (T0.delete u).root → img ((T0.delete u).par v) <+: img v) := by
  by_cases h : T0.par u ≠ T0.root ∧ ((T0.children (T0.par u)).erase u).card = 1
  · obtain ⟨c, hc, hdel⟩ := P32.delete_eq_of h
    rw [hdel]
    have hlc := P32.l_child hg huL hur
    have hcc : c ∈ T0.children (T0.par u) := Finset.mem_of_mem_erase (by rw [hc]; simp)
    have hpc : T0.par c = T0.par u := (mem_children.1 hcc).2.2
    have hpV : T0.par u ∈ T0.V := par_mem hg (leaves_subset huL)
    have hpl : T0.par u ∉ T0.leaves := by
      intro h'; rw [(mem_leaves.1 h').2] at hlc; simp at hlc
    have hcr : c ≠ T0.root := by
      intro h'; apply h.1; rw [← hpc, h', par_root hg]
    intro v hv
    have hvV : v ∈ T0.V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    by_cases hvc : v = c
    · rw [hvc]
      have hep := hz _ hpV hpl
      unfold eps at hep ⊢
      rw [if_neg h.1] at hep
      simp only [if_neg hcr, if_true]
      rw [hpc]
      refine ⟨by linarith, fun _ => ?_⟩
      exact (hpar _ hpV h.1).trans (hpc ▸ hpar c (hvc ▸ hvV) hcr)
    · unfold eps
      simp only [if_neg hvc]
      exact ⟨by first | trivial | rfl, fun hvr => by simpa [hvc] using hpar v hvV hvr⟩
  · rw [P32.delete_eq_of_not h]
    intro v hv
    exact ⟨rfl, fun hvr => hpar v (Finset.mem_of_mem_erase hv) hvr⟩
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {F : ℝ → ℝ} {st : St k} {r : Fin k}
theorem case_del (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (hsl : Slotted st r) (hnc : ∀ r', ¬ Committed st (st.C.tgt r) r')
    (hexp : ¬ T.nodes ⊆ st.K.vis) :
    StepOK S T F r st (delStep S st (st.C.tgt r)) := by
  set u := st.C.tgt r with hu
  have hWF := hS.1
  have huL := hI.tgt_leaf r
  have hm := stuck_mined hWF hI hst
  obtain ⟨hg, hxint⟩ := inv_game hWF hI
  have hnc' : ∀ r', ¬ Committed st u r' := hnc
  by_cases hreal : u ≠ (gst S st.C.es).tree.root ∧ ∃ ℓ ∈ (gst S st.C.es).tree.leaves, ℓ ≠ u
  swap
  · exfalso; apply hexp
    apply all_mined_explored hI
    apply noComm_all_mined hI huL hm hnc'
    intro w hw; by_contra hwu
    apply hreal; refine ⟨?_, w, hw, hwu⟩
    intro hur
    have h1 := root_leaf_V _ hg (hur ▸ huL) w (leaves_subset hw)
    exact hwu (h1.trans hur.symm)
  have hds : delStep S st u = ⟨st.K, { st.C with
      es := st.C.es ++ [Event.del u]
      slot := rm (gst S st.C.es).tree st.C.slot (gst S (st.C.es ++ [Event.del u])).x
      tgt := fun r' => if st.C.tgt r' = u then
          rm (gst S st.C.es).tree st.C.slot (gst S (st.C.es ++ [Event.del u])).x r'
        else st.C.tgt r' }⟩ := by
    unfold delStep; rw [if_pos hreal]
  rw [hds]
  obtain ⟨hur, hsurv⟩ := hreal
  obtain ⟨recs, hrun, hdep⟩ := hI.run
  have hG0 : gst S st.C.es = finalState k recs := gst_of hrun
  have hal : DelAllowed (finalState k recs) u := by rw [← hG0]; exact ⟨huL, hur, hsurv⟩
  have hrun1 := step_del hWF hrun hal
  rw [← hG0] at hrun1
  have hG1 : gst S (st.C.es ++ [Event.del u]) = ⟨(gst S st.C.es).tree.delete u,
      responseEnd (gst S st.C.es).x (S.delMove st.C.es (gst S st.C.es) u)⟩ := by
    rw [gst_of hrun1, finalState_snoc]
  obtain ⟨hfin1, hg1, hx1int, -⟩ := hWF _ _ hrun1
  rw [finalState_snoc] at hg1 hx1int
  set T0 := (gst S st.C.es).tree with hT0
  set x0 := (gst S st.C.es).x with hx0
  set zs := S.delMove st.C.es (gst S st.C.es) u with hzs
  set T1 := T0.delete u with hT1
  set x1 := responseEnd x0 zs with hx1
  change T1.IsGameTree at hg1
  change T1.IsIntConfig k x1 at hx1int
  have DS := P32.delStruct hg huL hur hsurv
  have hslV : ∀ r', st.C.slot r' ∈ T0.V := fun r' => leaves_subset (hI.slot_leaf r')
  have hx1V : ∀ v, v ∉ T0.V → x1 v = 0 :=
    fun v hv => hx1int.1 v (fun h => hv (DS.V_sub (leaves_subset h)))
  have hx1sum : ∑ v ∈ T0.V, x1 v = k := by
    rw [← hx1int.2.2]; symm
    apply Finset.sum_subset (fun v h => DS.V_sub (leaves_subset h))
    intro v _ hv; exact hx1int.1 v hv
  obtain ⟨hs1V, hs1c, hs1d⟩ := rm_spec T0 hg st.C.slot hslV x1 hx1V hx1sum
  set s1 := rm T0 st.C.slot x1 with hs1
  have hrm : rm T0 st.C.slot (gst S (st.C.es ++ [Event.del u])).x = s1 := by rw [hG1]
  rw [hrm]
  have hs1L : ∀ r', s1 r' ∈ T1.leaves := by
    intro r'; by_contra hn
    have h1 := hs1c (s1 r'); rw [hx1int.1 _ hn] at h1
    unfold cnt at h1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    exact h1 (Finset.mem_univ r') rfl
  set t1 : Fin k → ℕ := fun r' => if st.C.tgt r' = u then s1 r' else st.C.tgt r' with ht1
  set st' : St k := ⟨st.K, { st.C with es := st.C.es ++ [Event.del u], slot := s1, tgt := t1 }⟩
    with hst'
  have hTc : Tc S st' = T1 := by
    show (gst S (st.C.es ++ [Event.del u])).tree = T1; rw [hG1]
  have hxc : xc S st' = x1 := by
    show (gst S (st.C.es ++ [Event.del u])).x = x1; rw [hG1]
  have hpar0 : ∀ v ∈ T0.V, v ≠ T0.root → st.C.img (T0.par v) <+: st.C.img v := hI.img_par
  have hz0 : ∀ v ∈ T0.V, v ∉ T0.leaves → eps T0 st.C.img v = 0 := fun v hv hvl => by
    by_contra h; exact hvl (hI.eps_zero v hv h).1
  have hE := del_eps hg huL hur st.C.img hpar0 hz0
  have hL1 : ∀ w ∈ T1.leaves, w ∈ T0.leaves ∧ w ≠ u := by
    intro w hw; rw [DS.leaves] at hw; exact ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  have hL1' : ∀ w ∈ T0.leaves, w ≠ u → w ∈ T1.leaves := by
    intro w hw hwu; rw [DS.leaves]; exact Finset.mem_erase.2 ⟨hwu, hw⟩
  have n_img_vis : ∀ v ∈ T1.V, st.C.img v ∈ st.K.vis := fun v hv => hI.img_vis v (DS.V_sub hv)
  have n_img_par : ∀ v ∈ T1.V, v ≠ T1.root → st.C.img (T1.par v) <+: st.C.img v :=
    fun v hv => (hE v hv).2
  have n_eps_nn : ∀ v ∈ T1.V, 0 ≤ eps T1 st.C.img v := fun v hv => by
    rw [(hE v hv).1]; exact hI.eps_nn v (DS.V_sub hv)
  have n_eps_le : ∀ v ∈ T1.V, eps T1 st.C.img v ≤ 1 := fun v hv => by
    rw [(hE v hv).1]; exact hI.eps_le v (DS.V_sub hv)
  have n_eps_zero : ∀ v ∈ T1.V, eps T1 st.C.img v ≠ 0 →
      v ∈ T1.leaves ∧ st.C.ter v ≠ st.C.img v := by
    intro v hv he; rw [(hE v hv).1] at he
    obtain ⟨h1, h2⟩ := hI.eps_zero v (DS.V_sub hv) he
    refine ⟨hL1' v h1 ?_, h2⟩
    intro hvu; rw [hvu] at hv; exact del_notMem hv
  have n_ter_vis : ∀ w ∈ T1.leaves, st.C.ter w ∈ st.K.vis := fun w hw => hI.ter_vis w (hL1 w hw).1
  have n_img_ter : ∀ w ∈ T1.leaves, st.C.img w <+: st.C.ter w := fun w hw => hI.img_ter w (hL1 w hw).1
  have n_ter_len : ∀ w ∈ T1.leaves, (st.C.ter w).length ≤ (st.C.img w).length + 1 :=
    fun w hw => hI.ter_len w (hL1 w hw).1
  have n_tgt : ∀ r', t1 r' ∈ T1.leaves := by
    intro r'
    by_cases htu : st.C.tgt r' = u
    · have : t1 r' = s1 r' := by simp only [ht1, if_pos htu]
      rw [this]; exact hs1L r'
    · have : t1 r' = st.C.tgt r' := by simp only [ht1, if_neg htu]
      rw [this]; exact hL1' _ (hI.tgt_leaf r') htu
  have hrun' : ∃ recs', ctmRun S st'.C.es = some recs' ∧
      ∀ rc ∈ recs', rc.after.tree.DepthLE (T.depth : ℝ) := by
    refine ⟨_, hrun1, ?_⟩
    intro rc hrc
    rcases List.mem_append.1 hrc with h | h
    · exact hdep rc h
    · rw [List.mem_singleton] at h; subst h
      exact depth_le T1 hg1 st.C.img st.C.ter st.K.vis hI.vis_sub n_img_vis n_img_par n_eps_nn
        n_eps_le n_eps_zero n_ter_vis n_img_ter n_ter_len
  have hInv : Inv S T st' := by
    refine { hI with run := hrun', root0 := ?_, img_vis := ?_, img_par := ?_, eps_nn := ?_, eps_le := ?_, eps_zero := ?_, ter_vis := ?_, img_ter := ?_, ter_len := ?_, ter_inc := ?_, TER := ?_, NA := ?_, tgt_leaf := ?_, slot_leaf := ?_, cnt_slot := ?_ }
    · rw [hTc, DS.root]; exact hI.root0
    · rw [hTc]; exact n_img_vis
    · rw [hTc]; exact n_img_par
    · rw [hTc]; exact n_eps_nn
    · rw [hTc]; exact n_eps_le
    · rw [hTc]; exact n_eps_zero
    · rw [hTc]; exact n_ter_vis
    · rw [hTc]; exact n_img_ter
    · rw [hTc]; exact n_ter_len
    · rw [hTc]; intro a ha b hb hab; exact hI.ter_inc a (hL1 a ha).1 b (hL1 b hb).1 hab
    · rw [hTc]; intro b hb hnm
      obtain ⟨w, hw, hwb⟩ := hI.TER b hb hnm
      by_cases hwu : w = u
      · rw [hwu] at hwb
        obtain ⟨r', hc, -⟩ := gamma hI huL hm hb hnm hwb
        exact (hnc' r' hc).elim
      · exact ⟨w, hL1' w hw hwu, hwb⟩
    · intro b hb hnm
      obtain ⟨r', h1, h2⟩ := hI.NA b hb hnm
      by_cases htu : st.C.tgt r' = u
      · exact (hnc' r' (beta hI huL hm hb hnm h1 h2 htu)).elim
      · refine ⟨r', h1, ?_⟩
        have : t1 r' = st.C.tgt r' := by simp only [ht1, if_neg htu]
        show st.C.ter (t1 r') <+: st.K.pos r'
        rw [this]; exact h2
    · rw [hTc]; exact n_tgt
    · rw [hTc]; exact hs1L
    · rw [hxc]; exact hs1c
  have hlen0 : ∀ v ∈ T0.V.erase T0.root, 0 ≤ T0.len v := fun v hv =>
    (len_pos hg (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)).le
  have htc_fin : T0.transferCost x0 zs ≠ ⊤ := by
    have := hfin1; rw [playCost_snoc] at this
    exact ne_top_of_le_ne_top (ne_of_lt this) le_add_self
  have hOT := (ENNReal.ofReal_le_iff_le_toReal htc_fin).1 (transferCost_ge T0 hlen0 x0 zs)
  have hcost : cost S st' = cost S st + (T0.transferCost x0 zs).toReal :=
    cost_snoc hrun1 (ne_of_lt hfin1) (recsOf_of hrun)
  have hdc : 0 ≤ (T0.transferCost x0 zs).toReal := ENNReal.toReal_nonneg
  have hPB := pb st.K.pos st.C.img st.C.img st.C.tgt st.C.slot t1 s1 (fun r' => by
      by_cases htu : st.C.tgt r' = u
      · right
        refine ⟨by simp only [ht1, if_pos htu], ?_⟩
        rw [htu]; exact hsl.2 r' htu
      · left; simp only [ht1, if_neg htu]) (fun _ => rfl)
  have hlenE : ∀ v ∈ T0.V, v ≠ T0.root →
      ((st.C.img v).length : ℝ) - (st.C.img (T0.par v)).length ≤ T0.len v := by
    intro v hv hvr
    have := hI.eps_nn v hv
    unfold eps at this; rw [if_neg hvr] at this; linarith
  have hcnt : WTree.toReal (cnt st.C.slot) = WTree.toReal x0 := by
    funext v; simp only [WTree.toReal]; rw [hI.cnt_slot v]
  have hEmb : ∑ r', (rdist (st.C.img (st.C.slot r')) (st.C.img (s1 r')) : ℝ) ≤
      T0.OT (WTree.toReal x0) (WTree.toReal x1) := by
    calc _ ≤ ∑ r', tdist T0 (st.C.slot r') (s1 r') :=
          Finset.sum_le_sum (fun r' _ => embed_dist T0 hg st.C.img hpar0 hlenE (hslV r') (hs1V r'))
      _ ≤ _ := by rw [← hcnt]; exact hs1d
  have hx1u : x1 u = 0 := hx1int.1 u (fun h => del_notMem (leaves_subset h))
  have hQ1 : Qp S st' = ∑ w ∈ T0.leaves, eps T0 st.C.img w * (x1 w : ℝ) := by
    unfold Qp; rw [hTc, hxc]
    rw [Finset.sum_congr rfl (g := fun w => eps T0 st.C.img w * (x1 w : ℝ)) (fun w hw => by
      rw [(hE w (leaves_subset hw)).1])]
    rw [DS.leaves, Finset.sum_erase _ (by rw [hx1u]; simp)]
  refine ⟨hInv, rfl, ?_, Or.inr ?_⟩
  · have hQ0 : Qp S st = ∑ w ∈ T0.leaves, eps T0 st.C.img w * (x0 w : ℝ) := rfl
    have hQd : Qp S st' - Qp S st ≤ T0.OT (WTree.toReal x0) (WTree.toReal x1) := by
      rw [hQ1, hQ0, ← Finset.sum_sub_distrib]
      calc _ = ∑ w ∈ T0.leaves, eps T0 st.C.img w * ((x1 w : ℝ) - x0 w) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ _ := eps_sum_le_OT T0 hg (eps T0 st.C.img) (fun w hw => hI.eps_nn w (leaves_subset hw))
            (fun w hw hwr => by
              have h1 := (hpar0 w (leaves_subset hw) hwr).length_le
              have h1' : ((st.C.img (T0.par w)).length : ℝ) ≤ (st.C.img w).length := by
                exact_mod_cast h1
              unfold eps; rw [if_neg hwr]; linarith)
            (fun w _ hwr => by unfold eps; rw [if_pos hwr]) x0 x1
    have hPhi : Phi st' = ∑ r', (rdist (st.K.pos r') (st.C.img (t1 r')) : ℝ) := rfl
    have hPd : Pd st' = ∑ r', (rdist (st.C.img (t1 r')) (st.C.img (s1 r')) : ℝ) := rfl
    have hi0 : st'.C.img 0 = st.C.img 0 := rfl
    unfold Psi; rw [hPhi, hPd, hcost, hi0, sub_self, mul_zero, add_zero]
    unfold Phi Pd
    linarith
  · unfold mu
    rw [hTc]
    apply lex5
    have hcard : T1.leaves.card < T0.leaves.card := by
      rw [DS.leaves]; exact Finset.card_erase_lt_of_mem huL
    have ha := Finset.card_le_card (Finset.filter_subset_filter
      (fun w => st.C.ter w = st.C.img w ∧ st.C.img w = st.K.pos r) (fun w hw => (hL1 w hw).1))
    rcases ha.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl hcard⟩
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {F : ℝ → ℝ} {st : St k} {r : Fin k}
private theorem sortJ_idx_lt {J : Finset ℕ} {b : ℕ} (hb : b ∈ J) :
    (J.sort (· ≤ ·)).idxOf b < J.card := by
  rw [← Finset.length_sort (· ≤ ·)]
  exact List.idxOf_lt_length_iff.2 ((Finset.mem_sort _).2 hb)
private theorem sortJ_getD_idx {J : Finset ℕ} {b : ℕ} (hb : b ∈ J) :
    (J.sort (· ≤ ·)).getD ((J.sort (· ≤ ·)).idxOf b) 0 = b := by
  have h := sortJ_idx_lt hb
  rw [← Finset.length_sort (· ≤ ·)] at h
  rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]
private theorem sortJ_getD_mem {J : Finset ℕ} {i : ℕ} (hi : i < J.card) :
    (J.sort (· ≤ ·)).getD i 0 ∈ J := by
  have h : i < (J.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hi
  rw [List.getD_eq_getElem _ _ h]
  exact (Finset.mem_sort _).1 (List.getElem_mem h)
private theorem sortJ_getD_inj {J : Finset ℕ} {i j : ℕ} (hi : i < J.card) (hj : j < J.card)
    (h : (J.sort (· ≤ ·)).getD i 0 = (J.sort (· ≤ ·)).getD j 0) : i = j := by
  have hi' : i < (J.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hi
  have hj' : j < (J.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hj
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 h
private theorem snoc_pre_snoc {a : List ℕ} {i j : ℕ} (h : a ++ [i] <+: a ++ [j]) : i = j := by
  have := h.eq_of_length (by simp)
  simpa using this
theorem case_fork (hS : MaintainsCost S F) (hI : Inv S T st) (hst : ¬ Free st r)
    (hsl : Slotted st r) (hhome : st.C.ter (st.C.tgt r) = st.C.img (st.C.tgt r))
    (hc : 2 ≤ (Jset st (st.C.tgt r)).card) :
    StepOK S T F r st (forkStep S st (st.C.tgt r)) := by
  obtain ⟨st', hst'⟩ : ∃ st', st' = forkStep S st (st.C.tgt r) := ⟨_, rfl⟩
  rw [← hst']
  set u := st.C.tgt r with hu
  set J := Jset st u with hJ
  set c := J.card with hcdef
  set Js := J.sort (· ≤ ·) with hJs
  obtain ⟨recs, hrun, hdep⟩ := hI.run
  have hG : gst S st.C.es = finalState k recs := gst_of hrun
  set G := finalState k recs with hGdef
  set Tt := G.tree with hTt
  set x := G.x with hx
  have hg : Tt.IsGameTree := by have := (inv_game hS.1 hI).1; simpa [Tc, hG] using this
  have hxi : Tt.IsIntConfig k x := by have := (inv_game hS.1 hI).2; simpa [Tc, xc, hG] using this
  have huL : u ∈ Tt.leaves := by have := hI.tgt_leaf r; simpa [Tc, hG] using this
  have huV : u ∈ Tt.V := leaves_subset huL
  have hm := stuck_mined hS.1 hI hst
  have hp : st.K.pos r = st.C.img u := stuck_pos hst
  have hnotr : ¬ Committed st u r := fun h => h.2.2 hp
  have hJmem : ∀ r1, Committed st u r1 → branchIdx st u r1 ∈ J := fun r1 h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hbr : ∀ r1, Committed st u r1 → st.C.img u ++ [branchIdx st u r1] <+: st.K.pos r1 := by
    intro r1 hc1
    have h1 : st.C.img u <+: st.K.pos r1 := hhome ▸ hc1.2.1
    exact pre_child h1 (Ne.symm hc1.2.2)
  have hxu : c + 1 ≤ x u := by
    have hcs : cnt st.C.slot u = x u := by have := hI.cnt_slot u; simpa [xc, hG] using this
    rw [← hcs]
    have h1 : c ≤ (Finset.univ.filter (Committed st u)).card := Finset.card_image_le
    have h2 : insert r (Finset.univ.filter (Committed st u)) ⊆
        Finset.univ.filter (fun r' => st.C.slot r' = u) := by
      intro r1 hr1
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 ⊢
      rcases hr1 with rfl | hr1
      · exact hsl.1
      · exact hsl.2 r1 hr1.1
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem (by simpa using hnotr)] at h3
    unfold cnt; omega
  have hal : ForkAllowed G u c := ⟨huL, by show 3 ≤ x u; omega, hc, by show c ≤ x u - 1; omega⟩
  obtain ⟨hrun', hδ0, hδ1⟩ := step_fork hS.1 hrun hal
  set δ := (S.forkMove st.C.es G u c).1 with hδ
  set zs := (S.forkMove st.C.es G u c).2 with hzs
  set T' := Tt.fork u c δ with hT'def
  set x' := responseEnd x zs with hx'def
  have hc1 : 1 ≤ c := by omega
  set fr := Tt.fresh with hfr
  have hfr0 : (gst S st.C.es).tree.fresh = fr := by rw [hG]
  have hK : st'.K = st.K := by rw [hst']; rfl
  have hes : st'.C.es = st.C.es ++ [Event.fork u c] := by rw [hst']; rfl
  have hgst' : gst S st'.C.es = ⟨T', x'⟩ := by rw [hes, gst_of hrun', finalState_snoc]
  have hTc' : Tc S st' = T' := by show (gst S st'.C.es).tree = T'; rw [hgst']
  have hxc' : xc S st' = x' := by show (gst S st'.C.es).x = x'; rw [hgst']
  have hTc : Tc S st = Tt := by show (gst S st.C.es).tree = Tt; rw [hG]
  have hxc : xc S st = x := by show (gst S st.C.es).x = x; rw [hG]
  obtain ⟨hfin', hg', hxi', -⟩ := hS.1 _ _ hrun'
  rw [finalState_snoc] at hg' hxi'
  change T'.IsGameTree at hg'
  change T'.IsIntConfig k x' at hxi'
  have hslot : st'.C.slot = rm T' st.C.slot x' := by
    have h0 : st'.C.slot = rm (gst S (st.C.es ++ [Event.fork u c])).tree st.C.slot
        (gst S (st.C.es ++ [Event.fork u c])).x := by rw [hst']; rfl
    rw [h0, gst_of hrun', finalState_snoc]
  have htgt : ∀ r1, st'.C.tgt r1 = if Committed st u r1 then fr + Js.idxOf (branchIdx st u r1)
      else if st.C.tgt r1 = u then st'.C.slot r1 else st.C.tgt r1 := by
    intro r1
    have h0 : st'.C.tgt r1 = if Committed st u r1 then (gst S st.C.es).tree.fresh +
        Js.idxOf (branchIdx st u r1) else if st.C.tgt r1 = u then st'.C.slot r1
        else st.C.tgt r1 := by rw [hst']; rfl
    rw [h0, hfr0]
  have himg : ∀ v, st'.C.img v = if fr ≤ v ∧ v < fr + c then st.C.img u else st.C.img v := by
    intro v
    have h0 : st'.C.img v = if (gst S st.C.es).tree.fresh ≤ v ∧ v < (gst S st.C.es).tree.fresh + c
        then st.C.img u else st.C.img v := by rw [hst']; rfl
    rw [h0, hfr0]
  have hter : ∀ v, st'.C.ter v = if fr ≤ v ∧ v < fr + c then
      st.C.img u ++ [Js.getD (v - fr) 0] else st.C.ter v := by
    intro v
    have h0 : st'.C.ter v = if (gst S st.C.es).tree.fresh ≤ v ∧ v < (gst S st.C.es).tree.fresh + c
        then st.C.img u ++ [Js.getD (v - (gst S st.C.es).tree.fresh) 0] else st.C.ter v := by
      rw [hst']; rfl
    rw [h0, hfr0]
  have hfresh : ∀ v, v ∈ Tt.forkLabels c ↔ fr ≤ v ∧ v < fr + c := fun v => mem_forkLabels
  have hV' : ∀ v, v ∈ T'.V ↔ v ∈ Tt.V ∨ v ∈ Tt.forkLabels c := fun v => by
    rw [fork_V, Finset.mem_union]
  have hL' : ∀ v, v ∈ T'.leaves ↔ (v ∈ Tt.leaves ∧ v ≠ u) ∨ v ∈ Tt.forkLabels c :=
    fun v => mem_fork_leaves hg huL hc1
  have hroot' : T'.root = Tt.root := rfl
  have hrootV : Tt.root ∈ Tt.V := root_mem hg
  have hfV : ∀ v ∈ Tt.forkLabels c, v ∉ Tt.V := fun v hv hvV =>
    not_fresh_of_mem hvV ((hfresh v).1 hv)
  have img_old : ∀ v ∈ Tt.V, st'.C.img v = st.C.img v := fun v hv => by
    rw [himg, if_neg (not_fresh_of_mem hv)]
  have img_new : ∀ v ∈ Tt.forkLabels c, st'.C.img v = st.C.img u := fun v hv => by
    rw [himg, if_pos ((hfresh v).1 hv)]
  have ter_old : ∀ v ∈ Tt.V, st'.C.ter v = st.C.ter v := fun v hv => by
    rw [hter, if_neg (not_fresh_of_mem hv)]
  have ter_new : ∀ v ∈ Tt.forkLabels c, st'.C.ter v = st.C.img u ++ [Js.getD (v - fr) 0] :=
    fun v hv => by rw [hter, if_pos ((hfresh v).1 hv)]
  have hjnew : ∀ v ∈ Tt.forkLabels c, Js.getD (v - fr) 0 ∈ J := fun v hv => by
    have := (hfresh v).1 hv; exact sortJ_getD_mem (by omega)
  have I_img_vis := hI.img_vis; rw [hTc] at I_img_vis
  have I_img_par := hI.img_par; rw [hTc] at I_img_par
  have I_eps_nn := hI.eps_nn; rw [hTc] at I_eps_nn
  have I_eps_le := hI.eps_le; rw [hTc] at I_eps_le
  have I_eps_zero := hI.eps_zero; rw [hTc] at I_eps_zero
  have I_ter_vis := hI.ter_vis; rw [hTc] at I_ter_vis
  have I_img_ter := hI.img_ter; rw [hTc] at I_img_ter
  have I_ter_len := hI.ter_len; rw [hTc] at I_ter_len
  have I_ter_inc := hI.ter_inc; rw [hTc] at I_ter_inc
  have I_TER := hI.TER; rw [hTc] at I_TER
  have I_tgt_leaf := hI.tgt_leaf; rw [hTc] at I_tgt_leaf
  have I_slot_leaf := hI.slot_leaf; rw [hTc] at I_slot_leaf
  have I_cnt := hI.cnt_slot; rw [hxc] at I_cnt
  have I_root0 := hI.root0; rw [hTc] at I_root0
  have hepsu : eps Tt st.C.img u = 0 := by
    by_contra h0; exact (I_eps_zero u huV h0).2 hhome
  have eps_old : ∀ v ∈ Tt.V, eps T' st'.C.img v = eps Tt st.C.img v := by
    intro v hv
    unfold eps
    rw [hroot']
    split_ifs with h
    · rfl
    · rw [fork_len_of_mem hv, fork_par_of_mem hv, img_old v hv, img_old _ (par_mem hg hv)]
  have eps_new : ∀ v ∈ Tt.forkLabels c, eps T' st'.C.img v = δ := by
    intro v hv
    unfold eps
    rw [hroot', if_neg (by intro h; rw [h] at hv; exact hfV _ hv hrootV), fork_len_fresh hv, fork_par_fresh hv,
      img_new v hv, img_old u huV]
    ring
  have hlenu : st.C.img u ++ [0] ≠ st.C.img u := by
    intro h; have := congrArg List.length h; simp at this
  have hneimg : ∀ j, st.C.img u ++ [j] ≠ st.C.img u := by
    intro j h; have := congrArg List.length h; simp at this
  have N_img_vis : ∀ v ∈ T'.V, st'.C.img v ∈ st.K.vis := by
    intro v hv
    rcases (hV' v).1 hv with hv | hv
    · rw [img_old v hv]; exact I_img_vis v hv
    · rw [img_new v hv]; exact I_img_vis u huV
  have N_img_par : ∀ v ∈ T'.V, v ≠ T'.root → st'.C.img (T'.par v) <+: st'.C.img v := by
    intro v hv hvr
    rcases (hV' v).1 hv with hv | hv
    · rw [fork_par_of_mem hv, img_old v hv, img_old _ (par_mem hg hv)]
      exact I_img_par v hv hvr
    · rw [fork_par_fresh hv, img_new v hv, img_old u huV]
  have N_eps_nn : ∀ v ∈ T'.V, 0 ≤ eps T' st'.C.img v := by
    intro v hv
    rcases (hV' v).1 hv with hv | hv
    · rw [eps_old v hv]; exact I_eps_nn v hv
    · rw [eps_new v hv]; exact hδ0.le
  have N_eps_le : ∀ v ∈ T'.V, eps T' st'.C.img v ≤ 1 := by
    intro v hv
    rcases (hV' v).1 hv with hv | hv
    · rw [eps_old v hv]; exact I_eps_le v hv
    · rw [eps_new v hv]; exact hδ1
  have N_eps_zero : ∀ v ∈ T'.V, eps T' st'.C.img v ≠ 0 →
      v ∈ T'.leaves ∧ st'.C.ter v ≠ st'.C.img v := by
    intro v hv he
    rcases (hV' v).1 hv with hv | hv
    · rw [eps_old v hv] at he
      obtain ⟨h1, h2⟩ := I_eps_zero v hv he
      have hvu : v ≠ u := by rintro rfl; exact he hepsu
      exact ⟨(hL' v).2 (Or.inl ⟨h1, hvu⟩), by rw [ter_old v hv, img_old v hv]; exact h2⟩
    · exact ⟨(hL' v).2 (Or.inr hv), by rw [ter_new v hv, img_new v hv]; exact hneimg _⟩
  have N_ter_vis : ∀ w ∈ T'.leaves, st'.C.ter w ∈ st.K.vis := by
    intro w hw
    rcases (hL' w).1 hw with ⟨hw, -⟩ | hw
    · rw [ter_old w (leaves_subset hw)]; exact I_ter_vis w hw
    · rw [ter_new w hw]
      obtain ⟨r1, hr1, hr1j⟩ := Finset.mem_image.1 (hjnew w hw)
      have hc1' := (Finset.mem_filter.1 hr1).2
      rw [← hr1j]
      exact hI.vis_pre _ (hI.pos_vis r1) _ (hbr r1 hc1')
  have N_img_ter : ∀ w ∈ T'.leaves, st'.C.img w <+: st'.C.ter w := by
    intro w hw
    rcases (hL' w).1 hw with ⟨hw, -⟩ | hw
    · rw [ter_old w (leaves_subset hw), img_old w (leaves_subset hw)]; exact I_img_ter w hw
    · rw [ter_new w hw, img_new w hw]; exact List.prefix_append _ _
  have N_ter_len : ∀ w ∈ T'.leaves, (st'.C.ter w).length ≤ (st'.C.img w).length + 1 := by
    intro w hw
    rcases (hL' w).1 hw with ⟨hw, -⟩ | hw
    · rw [ter_old w (leaves_subset hw), img_old w (leaves_subset hw)]; exact I_ter_len w hw
    · rw [ter_new w hw, img_new w hw]; simp
  have N_ter_inc : ∀ a ∈ T'.leaves, ∀ b ∈ T'.leaves, a ≠ b → ¬ st'.C.ter a <+: st'.C.ter b := by
    intro a ha b hb hab
    rcases (hL' a).1 ha with ⟨ha, hau⟩ | ha <;> rcases (hL' b).1 hb with ⟨hb, hbu⟩ | hb
    · rw [ter_old a (leaves_subset ha), ter_old b (leaves_subset hb)]
      exact I_ter_inc a ha b hb hab
    · rw [ter_old a (leaves_subset ha), ter_new b hb]
      intro h
      rcases pre_snoc h with h | h
      · exact I_ter_inc a ha u huL hau (by rw [hhome]; exact h)
      · exact I_ter_inc u huL a ha (Ne.symm hau) (by rw [h, hhome]; exact List.prefix_append _ _)
    · rw [ter_new a ha, ter_old b (leaves_subset hb)]
      intro h
      exact I_ter_inc u huL b hb (Ne.symm hbu) (by rw [hhome]; exact (List.prefix_append _ _).trans h)
    · rw [ter_new a ha, ter_new b hb]
      intro h
      have h1 := snoc_pre_snoc h
      have ha' := (hfresh a).1 ha; have hb' := (hfresh b).1 hb
      have := sortJ_getD_inj (J := J) (i := a - fr) (j := b - fr) (by omega) (by omega) h1
      exact hab (by omega)
  have fresh_of : ∀ r1, Committed st u r1 → fr + Js.idxOf (branchIdx st u r1) ∈ Tt.forkLabels c ∧
      st'.C.ter (fr + Js.idxOf (branchIdx st u r1)) = st.C.img u ++ [branchIdx st u r1] := by
    intro r1 hc1
    have hlt : Js.idxOf (branchIdx st u r1) < c := sortJ_idx_lt (hJmem r1 hc1)
    have hmem : fr + Js.idxOf (branchIdx st u r1) ∈ Tt.forkLabels c := (hfresh _).2 ⟨by omega, by omega⟩
    refine ⟨hmem, ?_⟩
    rw [ter_new _ hmem, show fr + Js.idxOf (branchIdx st u r1) - fr = Js.idxOf (branchIdx st u r1) by omega,
      sortJ_getD_idx (hJmem r1 hc1)]
  have N_TER : ∀ b ∈ st.K.vis, ¬ Mined st.K b → ∃ w ∈ T'.leaves, st'.C.ter w <+: b := by
    intro b hb hnm
    obtain ⟨w, hw, hwb⟩ := I_TER b hb hnm
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨r1, hc1, hbr1⟩ := gamma hI (hI.tgt_leaf r) hm hb hnm hwb
      obtain ⟨hmem, hterv⟩ := fresh_of r1 hc1
      refine ⟨_, (hL' _).2 (Or.inr hmem), ?_⟩
      rw [hterv]
      have hub : st.C.img (st.C.tgt r) <+: b := hhome ▸ hwb
      have hne : b ≠ st.C.img (st.C.tgt r) := by rintro rfl; exact hnm hm
      have hlt : (st.C.img (st.C.tgt r)).length < b.length := by
        rcases lt_or_eq_of_le hub.length_le with h | h
        · exact h
        · exact absurd (hub.eq_of_length h).symm hne
      exact List.prefix_of_prefix_length_le (hbr r1 hc1) hbr1 (by simp; omega)
    · exact ⟨w, (hL' w).2 (Or.inl ⟨hw, hwu⟩), by rw [ter_old w (leaves_subset hw)]; exact hwb⟩
  have N_NA : ∀ b ∈ st.K.vis, ¬ Mined st.K b →
      ∃ r1, b <+: st.K.pos r1 ∧ st'.C.ter (st'.C.tgt r1) <+: st.K.pos r1 := by
    intro b hb hnm
    obtain ⟨r1, hb1, hb2⟩ := hI.NA b hb hnm
    refine ⟨r1, hb1, ?_⟩
    by_cases htu : st.C.tgt r1 = u
    · have hc1 := beta hI (hI.tgt_leaf r) hm hb hnm hb1 hb2 htu
      rw [htgt, if_pos hc1, (fresh_of r1 hc1).2]
      exact hbr r1 hc1
    · have hnc : ¬ Committed st u r1 := fun h => htu h.1
      rw [htgt, if_neg hnc, if_neg htu, ter_old _ (leaves_subset (I_tgt_leaf r1))]
      exact hb2
  have hslotV : ∀ r1, st.C.slot r1 ∈ T'.V := fun r1 =>
    (hV' _).2 (Or.inl (leaves_subset (I_slot_leaf r1)))
  have N_slot_leaf : ∀ r1, st'.C.slot r1 ∈ T'.leaves := by
    intro r1; rw [hslot]; exact rm_leaf T' hg' _ hslotV x' hxi' r1
  have N_tgt_leaf : ∀ r1, st'.C.tgt r1 ∈ T'.leaves := by
    intro r1
    rw [htgt]
    split_ifs with h1 h2
    · exact (hL' _).2 (Or.inr (fresh_of r1 h1).1)
    · exact N_slot_leaf r1
    · exact (hL' _).2 (Or.inl ⟨I_tgt_leaf r1, h2⟩)
  have hx'V : ∀ v, v ∉ T'.V → x' v = 0 := fun v hv => hxi'.1 v (fun h => hv (leaves_subset h))
  have hx'sum : ∑ v ∈ T'.V, x' v = k := by
    rw [← hxi'.2.2]; symm
    apply Finset.sum_subset leaves_subset
    intro v _ hv; exact hxi'.1 v hv
  obtain ⟨-, hrmc, hrmd⟩ := rm_spec T' hg' st.C.slot hslotV x' hx'V hx'sum
  have N_cnt : ∀ v, cnt st'.C.slot v = x' v := by intro v; rw [hslot]; exact hrmc v
  have N_run : ∃ recs', ctmRun S st'.C.es = some recs' ∧
      ∀ rc ∈ recs', rc.after.tree.DepthLE (T.depth : ℝ) := by
    refine ⟨_, by rw [hes]; exact hrun', ?_⟩
    intro rc hrc
    rcases List.mem_append.1 hrc with h | h
    · exact hdep rc h
    · rw [List.mem_singleton] at h; subst h
      exact depth_le T' hg' st'.C.img st'.C.ter st.K.vis hI.vis_sub N_img_vis N_img_par N_eps_nn
        N_eps_le N_eps_zero N_ter_vis N_img_ter N_ter_len
  have N_inv : Inv S T st' :=
    { run := N_run
      root0 := by rw [hTc']; exact I_root0
      vis_sub := by rw [hK]; exact hI.vis_sub
      root_vis := by rw [hK]; exact hI.root_vis
      vis_pre := by rw [hK]; exact hI.vis_pre
      dg_eq := by rw [hK]; exact hI.dg_eq
      pos_vis := by rw [hK]; exact hI.pos_vis
      img_vis := by rw [hTc', hK]; exact N_img_vis
      img_par := by rw [hTc']; exact N_img_par
      eps_nn := by rw [hTc']; exact N_eps_nn
      eps_le := by rw [hTc']; exact N_eps_le
      eps_zero := by rw [hTc']; exact N_eps_zero
      ter_vis := by rw [hTc', hK]; exact N_ter_vis
      img_ter := by rw [hTc']; exact N_img_ter
      ter_len := by rw [hTc']; exact N_ter_len
      ter_inc := by rw [hTc']; exact N_ter_inc
      TER := by rw [hTc', hK]; exact N_TER
      NA := by rw [hK]; exact N_NA
      tgt_leaf := by rw [hTc']; exact N_tgt_leaf
      slot_leaf := by rw [hTc']; exact N_slot_leaf
      cnt_slot := by rw [hxc']; exact N_cnt }
  have hlen' : ∀ v ∈ T'.V.erase T'.root, 0 ≤ T'.len v := fun v hv =>
    (len_pos hg' (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)).le
  have hOTnn : 0 ≤ T'.OT (WTree.toReal x) (WTree.toReal x') := by
    unfold WTree.OT
    exact Finset.sum_nonneg (fun v hv => mul_nonneg (hlen' v hv) (abs_nonneg _))
  have hfin2 : playCost (recs ++ [⟨G, Event.fork u c, ⟨T', x'⟩, T'.transferCost x zs⟩]) ≠ ⊤ :=
    hfin'.ne
  have hne : T'.transferCost x zs ≠ ⊤ := by
    rw [playCost_snoc] at hfin2
    exact ne_top_of_le_ne_top hfin2 le_add_self
  have hOTle : T'.OT (WTree.toReal x) (WTree.toReal x') ≤ (T'.transferCost x zs).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).1 (transferCost_ge T' hlen' x zs)
  have hcost : cost S st' = cost S st + (T'.transferCost x zs).toReal := by
    unfold cost; rw [hes]; exact cost_snoc hrun' hfin2 (recsOf_of hrun)
  have hQ : Qp S st' - Qp S st ≤ T'.OT (WTree.toReal x) (WTree.toReal x') := by
    unfold Qp; rw [hTc', hxc', hTc, hxc]
    have e1 : ∑ w ∈ T'.leaves, eps T' st'.C.img w * (x w : ℝ) =
        ∑ w ∈ Tt.leaves, eps Tt st.C.img w * (x w : ℝ) := by
      rw [fork_leaves hg huL hc1, Finset.sum_union (Finset.disjoint_of_subset_left
        ((Finset.erase_subset _ _).trans leaves_subset) forkLabels_disj)]
      have h0 : ∑ w ∈ Tt.forkLabels c, eps T' st'.C.img w * (x w : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro w hw
        rw [hxi.1 w (fun h => hfV w hw (leaves_subset h))]; simp
      rw [h0, add_zero, ← Finset.sum_erase_add _ _ huL, hepsu, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro w hw
      rw [eps_old w (leaves_subset (Finset.mem_of_mem_erase hw))]
    have e2 := eps_sum_le_OT T' hg' (fun w => eps T' st'.C.img w)
      (fun w hw => N_eps_nn w (leaves_subset hw))
      (fun w hw hwr => by
        have h1 := (N_img_par w (leaves_subset hw) hwr).length_le
        unfold eps; rw [if_neg hwr]
        have : ((st'.C.img (T'.par w)).length : ℝ) ≤ (st'.C.img w).length := by exact_mod_cast h1
        linarith)
      (fun w _ hwr => by unfold eps; rw [if_pos hwr]) x x'
    simp only [mul_sub, Finset.sum_sub_distrib] at e2
    rw [← e1]; linarith
  have hcond : ∀ r1, st'.C.img (st'.C.tgt r1) = st.C.img (st.C.tgt r1) ∨
      (st'.C.tgt r1 = st'.C.slot r1 ∧ st.C.slot r1 = st.C.tgt r1) := by
    intro r1
    by_cases h1 : Committed st u r1
    · left; rw [htgt, if_pos h1, img_new _ (fresh_of r1 h1).1, h1.1]
    · by_cases h2 : st.C.tgt r1 = u
      · right; rw [htgt, if_neg h1, if_pos h2]; exact ⟨rfl, (hsl.2 r1 h2).trans h2.symm⟩
      · left; rw [htgt, if_neg h1, if_neg h2, img_old _ (leaves_subset (I_tgt_leaf r1))]
  have hsame : ∀ r1, st'.C.img (st.C.slot r1) = st.C.img (st.C.slot r1) := fun r1 =>
    img_old _ (leaves_subset (I_slot_leaf r1))
  have hpb := pb st.K.pos st.C.img st'.C.img st.C.tgt st.C.slot st'.C.tgt st'.C.slot hcond hsame
  have hlenimg : ∀ v ∈ T'.V, v ≠ T'.root →
      ((st'.C.img v).length : ℝ) - (st'.C.img (T'.par v)).length ≤ T'.len v := by
    intro v hv hvr
    have := N_eps_nn v hv
    unfold eps at this; rw [if_neg hvr] at this; linarith
  have hemb : ∑ r1, (rdist (st'.C.img (st.C.slot r1)) (st'.C.img (st'.C.slot r1)) : ℝ) ≤
      T'.OT (WTree.toReal x) (WTree.toReal x') := by
    have hcnt : cnt st.C.slot = x := funext I_cnt
    calc ∑ r1, (rdist (st'.C.img (st.C.slot r1)) (st'.C.img (st'.C.slot r1)) : ℝ)
        ≤ ∑ r1, tdist T' (st.C.slot r1) (st'.C.slot r1) := by
          apply Finset.sum_le_sum; intro r1 _
          exact embed_dist T' hg' st'.C.img N_img_par hlenimg (hslotV r1)
            (leaves_subset (N_slot_leaf r1))
      _ ≤ _ := by rw [hslot, ← hcnt]; exact hrmd
  have hpot : Psi S st' - Psi S st ≤ 3 * (cost S st' - cost S st) +
      k * (((st'.C.img 0).length : ℝ) - (st.C.img 0).length) := by
    have h0img : st'.C.img 0 = st.C.img 0 := by rw [← I_root0]; exact img_old _ hrootV
    rw [h0img, sub_self, mul_zero, add_zero, hcost]
    unfold Psi Phi Pd
    rw [hK]
    linarith
  have hmu : mu S T F (st.K.pos r) st' < mu S T F (st.K.pos r) st := by
    unfold mu
    apply lex5
    left
    rw [hTc', hTc]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter]; exact ⟨huL, hhome, hp.symm⟩
      · simp only [Finset.mem_filter, not_and]
        intro h
        rcases (hL' u).1 h with ⟨-, h1⟩ | h1
        · exact absurd rfl h1
        · exact absurd huV (hfV u h1)
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      obtain ⟨hw1, hw2, hw3⟩ := hw
      rcases (hL' w).1 hw1 with ⟨hwL, -⟩ | hwf
      · rw [ter_old w (leaves_subset hwL), img_old w (leaves_subset hwL)] at hw2
        rw [img_old w (leaves_subset hwL)] at hw3
        exact ⟨hwL, hw2, hw3⟩
      · rw [ter_new w hwf, img_new w hwf] at hw2; exact absurd hw2 (hneimg _)
  exact ⟨N_inv, hK, hpot, Or.inr hmu⟩
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {F : ℝ → ℝ} {st : St k} {r : Fin k}
private theorem ce_eps_ne (Tr : WTree) (img : ℕ → List ℕ) {u v : ℕ} (τ : ℝ) (hvu : v ≠ u) :
    eps (Tr.elongAt u τ) img v = eps Tr img v := by
  unfold eps
  show (if v = Tr.root then (0 : ℝ) else (Tr.elongAt u τ).len v - _) =
    if v = Tr.root then 0 else Tr.len v - _
  rw [show (Tr.elongAt u τ).len v = Tr.len v from P32.setLen_len_ne Tr u _ hvu]; rfl
private theorem ce_eps_u (Tr : WTree) (img : ℕ → List ℕ) {u : ℕ} (τ : ℝ) (hur : u ≠ Tr.root) :
    eps (Tr.elongAt u τ) img u = eps Tr img u + τ := by
  unfold eps
  show (if u = Tr.root then (0 : ℝ) else (Tr.elongAt u τ).len u - _) = _
  rw [if_neg hur, if_neg hur, show (Tr.elongAt u τ).len u = Tr.len u + τ from P32.setLen_len_self Tr u _]
  show Tr.len u + τ - (((img u).length : ℝ) - (img (Tr.par u)).length) = _
  ring
private theorem ce_block (plan : ℝ → ℕ → ℕ) (u : ℕ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hreg : ∀ s₁ : ℝ, 0 ≤ s₁ → plan s₁ u < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ plan s₀ u < 2 ∧ ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ plan s u) :
    0 ≤ blockTime plan u τ₁ ∧ blockTime plan u τ₁ ≤ τ₁ ∧
      (∀ s ∈ Set.Ico 0 (blockTime plan u τ₁), 2 ≤ plan s u) ∧
      (blockTime plan u τ₁ < τ₁ → plan (blockTime plan u τ₁) u < 2) := by
  unfold blockTime
  split_ifs with h1 h2
  · exact ⟨hτ₁.le, le_rfl, h1, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨hs, hlt, hall⟩ := h2.choose_spec
    exact ⟨hs.1, hs.2.le, hall, fun _ => hlt⟩
  · exfalso
    push Not at h1
    obtain ⟨s₁, hs₁, hp⟩ := h1
    obtain ⟨s₀, h0, h01, hp0, hall⟩ := hreg s₁ hs₁.1 hp
    exact h2 ⟨s₀, ⟨h0, lt_of_le_of_lt h01 hs₁.2⟩, hp0, fun s hs => hall s hs.1 hs.2⟩
theorem case_elong (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    (hI : Inv S T st) (hst : ¬ Free st r)
    (hsl : Slotted st r) (hnh : st.C.ter (st.C.tgt r) ≠ st.C.img (st.C.tgt r))
    (hcm : ∃ r', Committed st (st.C.tgt r) r')
    (hnr : st.C.tgt r ≠ (gst S st.C.es).tree.root)
    (he : eps (gst S st.C.es).tree st.C.img (st.C.tgt r) < 1) :
    StepOK S T F r st (elongStep S st (st.C.tgt r)) := by
  have hWF := hS.1
  obtain ⟨recs, hrun, hdep⟩ := hI.run
  have hGst : gst S st.C.es = finalState k recs := gst_of hrun
  have hrecs : recsOf S st.C.es = recs := recsOf_of hrun
  set u := st.C.tgt r with hu
  set G := finalState k recs with hG
  set Tr := G.tree with hTr
  have hTc : Tc S st = Tr := by simp only [Tc, hGst, hTr]
  have hxc : xc S st = G.x := by simp only [xc, hGst]
  obtain ⟨hgame, hint⟩ := inv_game hWF hI
  have oimg_vis : ∀ v ∈ Tr.V, st.C.img v ∈ st.K.vis := by rw [← hTc]; exact hI.img_vis
  have oimg_par : ∀ v ∈ Tr.V, v ≠ Tr.root → st.C.img (Tr.par v) <+: st.C.img v := by
    rw [← hTc]; exact hI.img_par
  have oeps_zero : ∀ v ∈ Tr.V, eps Tr st.C.img v ≠ 0 → v ∈ Tr.leaves ∧ st.C.ter v ≠ st.C.img v := by
    rw [← hTc]; exact hI.eps_zero
  have oter_vis : ∀ w ∈ Tr.leaves, st.C.ter w ∈ st.K.vis := by rw [← hTc]; exact hI.ter_vis
  have oimg_ter : ∀ w ∈ Tr.leaves, st.C.img w <+: st.C.ter w := by rw [← hTc]; exact hI.img_ter
  have oter_len : ∀ w ∈ Tr.leaves, (st.C.ter w).length ≤ (st.C.img w).length + 1 := by
    rw [← hTc]; exact hI.ter_len
  have oter_inc : ∀ a ∈ Tr.leaves, ∀ b ∈ Tr.leaves, a ≠ b → ¬ st.C.ter a <+: st.C.ter b := by
    rw [← hTc]; exact hI.ter_inc
  have oTER : ∀ b ∈ st.K.vis, ¬ Mined st.K b → ∃ w ∈ Tr.leaves, st.C.ter w <+: b := by
    rw [← hTc]; exact hI.TER
  have otgt : ∀ x, st.C.tgt x ∈ Tr.leaves := by rw [← hTc]; exact hI.tgt_leaf
  have oroot0 : Tr.root = 0 := by rw [← hTc]; exact hI.root0
  have oeps_nn : ∀ v ∈ Tr.V, 0 ≤ eps Tr st.C.img v := by rw [← hTc]; exact hI.eps_nn
  have oeps_le : ∀ v ∈ Tr.V, eps Tr st.C.img v ≤ 1 := by rw [← hTc]; exact hI.eps_le
  have oslot : ∀ x, st.C.slot x ∈ Tr.leaves := by rw [← hTc]; exact hI.slot_leaf
  rw [hTc] at hgame; rw [hTc, hxc] at hint
  have huL : u ∈ Tr.leaves := otgt r
  have huV : u ∈ Tr.V := leaves_subset huL
  have hur : u ≠ Tr.root := by rw [hTr, ← hGst]; exact hnr
  have heu : eps Tr st.C.img u < 1 := by rw [hTr, ← hGst]; exact he
  have hp := stuck_pos hst
  obtain ⟨r1, hc1⟩ := hcm
  have hr1 : r1 ≠ r := by
    intro h; apply hc1.2.2; rw [h, hp]
  have hx2 : 2 ≤ G.x u := by
    have hc := hI.cnt_slot u
    rw [hxc] at hc
    rw [← hc]; unfold cnt
    have hsub : ({r, r1} : Finset (Fin k)) ⊆ Finset.univ.filter (fun x => st.C.slot x = u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact hsl.1
      · exact hsl.2 x hc1.1
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hr1)] at this; exact this
  have hal : ElongAllowed G u := ⟨huL, hur, hx2⟩
  set plan := S.elongPlan st.C.es G u with hplan
  have hplan' : S.elongPlan st.C.es (gst S st.C.es) u = plan := by rw [hGst]
  set τ₁ := min (1 - eps Tr st.C.img u) (Tr.len u) with hτ₁
  have hlenu : 0 < Tr.len u := len_pos hgame huV hur
  have hτ₁0 : 0 < τ₁ := lt_min (by linarith) hlenu
  have hτdef : elongTau S st u = blockTime plan u τ₁ := by
    unfold elongTau; rw [hplan', hGst]
  set τ := elongTau S st u with hτ
  obtain ⟨hτ0, hτle, h2, hblk⟩ := hτdef ▸ ce_block plan u hτ₁0 (hReg st.C.es G u hal)
  have hrun' := step_elong hWF hrun hal hτ0 h2
  set rec : StepRecord := ⟨G, .elong u τ, ⟨Tr.elongAt u τ, plan τ⟩,
      ENNReal.ofReal (Tr.OT (WTree.toReal G.x) (WTree.toReal (plan 0))) +
        Tr.elongCost u τ (fun s => WTree.toReal (plan s))⟩ with hrec
  have hgst' : gst S (st.C.es ++ [Event.elong u τ]) = ⟨Tr.elongAt u τ, plan τ⟩ := by
    rw [gst_of hrun', finalState_snoc]
  obtain ⟨hfin', hgame', hint', -⟩ := hWF _ _ hrun'
  rw [finalState_snoc] at hgame' hint'
  change (Tr.elongAt u τ).IsGameTree at hgame'
  change (Tr.elongAt u τ).IsIntConfig k (plan τ) at hint'
  have hintT : Tr.IsIntConfig k (plan τ) := hint'
  obtain ⟨-, -, -, hpl⟩ := hWF _ _ hrun
  obtain ⟨hzint, hzmeas⟩ := hpl u hal
  have hz : ∀ s ∈ Set.Icc 0 τ, (Tr.elongAt u s).IsIntConfig k (plan s) :=
    fun s hs => hzint s hs.1
  have hzm : ∀ v, Measurable (fun s : ℝ => (plan s v : ℝ)) :=
    fun v => Measurable.fun_comp (fun ⦃t⦄ _ => trivial) (hzmeas v)
  set s' := rm Tr st.C.slot (plan τ) with hs'
  have hslV : ∀ x, st.C.slot x ∈ Tr.V := fun x => leaves_subset (oslot x)
  have hx'V : ∀ v, v ∉ Tr.V → plan τ v = 0 := fun v hv => hintT.1 v (fun h => hv (leaves_subset h))
  have hx'sum : ∑ v ∈ Tr.V, plan τ v = k := by
    rw [← hintT.2.2]; symm
    apply Finset.sum_subset leaves_subset
    intro v _ hv; exact hintT.1 v hv
  obtain ⟨hs'V, hs'cnt, hs'OT⟩ := rm_spec Tr hgame st.C.slot hslV (plan τ) hx'V hx'sum
  have hs'L : ∀ x, s' x ∈ Tr.leaves := fun x => rm_leaf Tr hgame st.C.slot hslV (plan τ) hintT x
  set st' := elongStep S st u with hst'
  have hes' : st'.C.es = st.C.es ++ [Event.elong u τ] := rfl
  have hTc' : Tc S st' = Tr.elongAt u τ := by
    show (gst S st'.C.es).tree = _; rw [hes', hgst']
  have hxc' : xc S st' = plan τ := by
    show (gst S st'.C.es).x = _; rw [hes', hgst']
  have hslot' : st'.C.slot = s' := by
    show rm (gst S st.C.es).tree st.C.slot (gst S (st.C.es ++ [Event.elong u τ])).x = s'
    rw [hgst', hGst]
  have himg' : st'.C.img = st.C.img := rfl
  have hter' : st'.C.ter = st.C.ter := rfl
  have htgt' : st'.C.tgt = st.C.tgt := rfl
  have hK' : st'.K = st.K := rfl
  have epsN : ∀ v, v ≠ u → eps (Tr.elongAt u τ) st.C.img v = eps Tr st.C.img v :=
    fun v hv => ce_eps_ne Tr st.C.img τ hv
  have epsU : eps (Tr.elongAt u τ) st.C.img u = eps Tr st.C.img u + τ := ce_eps_u Tr st.C.img τ hur
  have heps_nn := oeps_nn
  have heps_le := oeps_le
  have heps1 : eps Tr st.C.img u + τ ≤ 1 := by
    have : τ ≤ 1 - eps Tr st.C.img u := hτle.trans (min_le_left _ _)
    linarith
  have hI' : Inv S T st' := by
    refine
      { run := ?_, root0 := ?_, vis_sub := hI.vis_sub, root_vis := hI.root_vis,
        vis_pre := hI.vis_pre, dg_eq := hI.dg_eq, pos_vis := hI.pos_vis, img_vis := ?_,
        img_par := ?_, eps_nn := ?_, eps_le := ?_, eps_zero := ?_, ter_vis := ?_,
        img_ter := ?_, ter_len := ?_, ter_inc := ?_, TER := ?_, NA := ?_, tgt_leaf := ?_,
        slot_leaf := ?_, cnt_slot := ?_ }
    · refine ⟨recs ++ [rec], hrun', ?_⟩
      intro rc hrc
      rcases List.mem_append.1 hrc with h | h
      · exact hdep rc h
      · rw [List.mem_singleton] at h; subst h
        show (Tr.elongAt u τ).DepthLE (T.depth : ℝ)
        apply depth_le (Tr.elongAt u τ) hgame' st.C.img st.C.ter st.K.vis hI.vis_sub
        · intro v hv; exact oimg_vis v hv
        · intro v hv hvr; exact oimg_par v hv hvr
        · intro v hv
          by_cases hvu : v = u
          · rw [hvu, epsU]; linarith [heps_nn u huV]
          · rw [epsN v hvu]; exact heps_nn v hv
        · intro v hv
          by_cases hvu : v = u
          · rw [hvu, epsU]; exact heps1
          · rw [epsN v hvu]; exact heps_le v hv
        · intro v hv hne
          by_cases hvu : v = u
          · rw [hvu]; exact ⟨huL, hnh⟩
          · rw [epsN v hvu] at hne
            exact oeps_zero v hv hne
        · intro w hw; exact oter_vis w hw
        · intro w hw; exact oimg_ter w hw
        · intro w hw; exact oter_len w hw
    · rw [hTc']; exact oroot0
    · rw [hTc']; intro v hv; exact oimg_vis v hv
    · rw [hTc']; intro v hv hvr; exact oimg_par v hv hvr
    · rw [hTc']; intro v hv
      show 0 ≤ eps (Tr.elongAt u τ) st.C.img v
      by_cases hvu : v = u
      · rw [hvu, epsU]; linarith [heps_nn u huV]
      · rw [epsN v hvu]; exact heps_nn v hv
    · rw [hTc']; intro v hv
      show eps (Tr.elongAt u τ) st.C.img v ≤ 1
      by_cases hvu : v = u
      · rw [hvu, epsU]; exact heps1
      · rw [epsN v hvu]; exact heps_le v hv
    · rw [hTc']; intro v hv hne
      change eps (Tr.elongAt u τ) st.C.img v ≠ 0 at hne
      by_cases hvu : v = u
      · rw [hvu]; exact ⟨huL, hnh⟩
      · rw [epsN v hvu] at hne
        exact oeps_zero v hv hne
    · rw [hTc']; intro w hw; exact oter_vis w hw
    · rw [hTc']; intro w hw; exact oimg_ter w hw
    · rw [hTc']; intro w hw; exact oter_len w hw
    · rw [hTc']; intro a ha b hb hab; exact oter_inc a ha b hb hab
    · rw [hTc']; intro b hb hnm; exact oTER b hb hnm
    · intro b hb hnm; exact hI.NA b hb hnm
    · rw [hTc']; intro x; exact otgt x
    · rw [hTc', hslot']; intro x; exact hs'L x
    · rw [hxc', hslot']; exact hs'cnt
  have hfinne : playCost (recs ++ [rec]) ≠ ⊤ := hfin'.ne
  have hrecne : rec.cost ≠ ⊤ := by
    rw [playCost_snoc] at hfinne; exact (ENNReal.add_ne_top.1 hfinne).2
  have hcost : cost S st' = cost S st + rec.cost.toReal := cost_snoc hrun' hfinne hrecs
  set C := rec.cost.toReal with hC
  have hrc : rec.cost = ENNReal.ofReal (Tr.OT (WTree.toReal G.x) (WTree.toReal (plan 0))) +
      Tr.elongCost u τ (fun s => WTree.toReal (plan s)) := rfl
  have hC1 : Tr.OT (WTree.toReal G.x) (WTree.toReal (plan τ)) ≤ C := by
    have h := elong_cost_ge_OT Tr hgame u huL hur G.x hint hτ0 plan hz hzm
    rw [← hrc] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hrecne).1 h
  have hτl : τ ≤ Tr.len u := hτle.trans (min_le_right _ _)
  have hC2 : Tr.OT (WTree.toReal G.x) (WTree.toReal (plan τ)) + τ * (plan τ u : ℝ) ≤ 2 * C := by
    have h := elong_cost_ge_OT_add Tr hgame u huL hur G.x hint hτ0 plan hz hzm hτl
    rw [← hrc] at h
    have h2ne : 2 * rec.cost ≠ ⊤ := ENNReal.mul_ne_top (by simp) hrecne
    have := (ENNReal.ofReal_le_iff_le_toReal h2ne).1 h
    rwa [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by simp] at this
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hcntx : WTree.toReal (cnt st.C.slot) = WTree.toReal G.x := by
    funext v; simp only [WTree.toReal]; rw [hI.cnt_slot v, hxc]
  set OTx := Tr.OT (WTree.toReal G.x) (WTree.toReal (plan τ)) with hOTx
  have hPd : Pd st' - Pd st ≤ OTx := by
    have hlen : ∀ v ∈ Tr.V, v ≠ Tr.root →
        ((st.C.img v).length : ℝ) - (st.C.img (Tr.par v)).length ≤ Tr.len v := by
      intro v hv hvr
      have := oeps_nn v hv
      unfold eps at this; rw [if_neg hvr] at this; linarith
    have h1 : Pd st' - Pd st ≤ ∑ x, (rdist (st.C.img (st.C.slot x)) (st.C.img (s' x)) : ℝ) := by
      unfold Pd
      rw [himg', htgt', hslot', ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro x _
      have := rdist_triangle (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) (st.C.img (s' x))
      have h' : ((rdist (st.C.img (st.C.tgt x)) (st.C.img (s' x)) : ℕ) : ℝ) ≤
          (rdist (st.C.img (st.C.tgt x)) (st.C.img (st.C.slot x)) : ℝ) +
          (rdist (st.C.img (st.C.slot x)) (st.C.img (s' x)) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ∑ x, (rdist (st.C.img (st.C.slot x)) (st.C.img (s' x)) : ℝ) ≤
        ∑ x, tdist Tr (st.C.slot x) (s' x) :=
      Finset.sum_le_sum (fun x _ => embed_dist Tr hgame st.C.img oimg_par hlen (hslV x) (hs'V x))
    have h3 := hs'OT
    rw [hcntx] at h3
    linarith
  have hQ : Qp S st' - Qp S st ≤ τ * (plan τ u : ℝ) + OTx := by
    have e1 : Qp S st' = ∑ w ∈ Tr.leaves, eps (Tr.elongAt u τ) st.C.img w * (plan τ w : ℝ) := by
      unfold Qp; rw [hTc', hxc']; rfl
    have e2 : Qp S st = ∑ w ∈ Tr.leaves, eps Tr st.C.img w * (G.x w : ℝ) := by
      unfold Qp; rw [hTc, hxc]
    have e3 : ∑ w ∈ Tr.leaves, eps (Tr.elongAt u τ) st.C.img w * (plan τ w : ℝ) =
        ∑ w ∈ Tr.leaves, eps Tr st.C.img w * (plan τ w : ℝ) + τ * (plan τ u : ℝ) := by
      have : ∀ w ∈ Tr.leaves, eps (Tr.elongAt u τ) st.C.img w * (plan τ w : ℝ) =
          eps Tr st.C.img w * (plan τ w : ℝ) + (if w = u then τ * (plan τ u : ℝ) else 0) := by
        intro w _
        by_cases hwu : w = u
        · rw [if_pos hwu, hwu, epsU]; ring
        · rw [if_neg hwu, epsN w hwu]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' Tr.leaves u,
        if_pos huL]
    have e4 := eps_sum_le_OT Tr hgame (eps Tr st.C.img)
      (fun w hw => oeps_nn w (leaves_subset hw))
      (fun w hw hwr => by
        unfold eps; rw [if_neg hwr]
        have := (oimg_par w (leaves_subset hw) hwr).length_le
        have : ((st.C.img (Tr.par w)).length : ℝ) ≤ (st.C.img w).length := by exact_mod_cast this
        linarith)
      (fun w _ hwr => by unfold eps; rw [if_pos hwr]) G.x (plan τ)
    rw [e1, e2, e3]
    have e5 : ∑ w ∈ Tr.leaves, eps Tr st.C.img w * ((plan τ w : ℝ) - G.x w) =
        ∑ w ∈ Tr.leaves, eps Tr st.C.img w * (plan τ w : ℝ) -
          ∑ w ∈ Tr.leaves, eps Tr st.C.img w * (G.x w : ℝ) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro w _; ring
    linarith
  have hPhi : Phi st' = Phi st := rfl
  refine ⟨hI', rfl, ?_, Or.inr ?_⟩
  · unfold Psi
    rw [hcost, himg', hPhi]
    linarith
  · 
    have hlamne : (Tr.leaves.erase Tr.root).Nonempty := ⟨u, Finset.mem_erase.2 ⟨hur, huL⟩⟩
    have hL : lam S st = (Tr.leaves.erase Tr.root).inf' hlamne Tr.len := by
      unfold lam; rw [hTc, dif_pos hlamne]
    have hL' : lam S st' = (Tr.leaves.erase Tr.root).inf' hlamne (Tr.elongAt u τ).len := by
      unfold lam; rw [hTc', dif_pos (by exact hlamne)]; rfl
    have hLpos : 0 < lam S st := by
      rw [hL, Finset.lt_inf'_iff]; intro b hb
      exact len_pos hgame (leaves_subset (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
    have hLu : lam S st ≤ Tr.len u := by
      rw [hL]; exact Finset.inf'_le _ (Finset.mem_erase.2 ⟨hur, huL⟩)
    have hLL : lam S st ≤ lam S st' := by
      rw [hL', Finset.le_inf'_iff]; intro b hb
      have h1 : lam S st ≤ Tr.len b := by rw [hL]; exact Finset.inf'_le _ hb
      by_cases hbu : b = u
      · rw [hbu] at h1 ⊢
        rw [show (Tr.elongAt u τ).len u = Tr.len u + τ from P32.setLen_len_self Tr u _]; linarith
      · rw [show (Tr.elongAt u τ).len b = Tr.len b from P32.setLen_len_ne Tr u _ hbu]; exact h1
    have hc12 : ∀ (P : ℕ → Prop), (Tr.elongAt u τ).leaves.filter P = Tr.leaves.filter P :=
      fun P => rfl
    unfold mu
    rw [hTc', hTc]
    apply lex5
    by_cases hfull : 1 ≤ eps Tr st.C.img u + τ
    · right; refine ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, ?_, ?_⟩
        · simp only [Finset.mem_filter]; exact ⟨huL, hur, hnh, heu⟩
        · simp only [Finset.mem_filter, not_and, not_lt]
          intro _ _ _
          show 1 ≤ eps (Tr.elongAt u τ) st.C.img u
          rw [epsU]; exact hfull
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
        have hwu : w ≠ u := by
          intro hwu; rw [hwu] at hw4
          change eps (Tr.elongAt u τ) st.C.img u < 1 at hw4
          rw [epsU] at hw4; linarith
        refine ⟨hw1, hw2, hw3, ?_⟩
        change eps (Tr.elongAt u τ) st.C.img w < 1 at hw4
        rwa [epsN w hwu] at hw4
    · push Not at hfull
      right; refine ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨?_, Or.inl ?_⟩⟩⟩
      · congr 1
        apply Finset.filter_congr
        intro w _
        show (w ≠ Tr.root ∧ st.C.ter w ≠ st.C.img w ∧ eps (Tr.elongAt u τ) st.C.img w < 1) ↔
          (w ≠ Tr.root ∧ st.C.ter w ≠ st.C.img w ∧ eps Tr st.C.img w < 1)
        by_cases hwu : w = u
        · subst hwu; rw [epsU]
          exact ⟨fun h => ⟨h.1, h.2.1, heu⟩, fun h => ⟨h.1, h.2.1, hfull⟩⟩
        · rw [epsN w hwu]
      · 
        have hCL : lam S st ≤ C := by
          refine hLu.trans ?_
          by_cases hlt : τ < τ₁
          · have hzl := hblk hlt
            have h := elong_cost_ge_len Tr hgame u huL hur G.x hint hτ0 plan hz hzm hx2 hzl
            rw [← hrc] at h
            exact (ENNReal.ofReal_le_iff_le_toReal hrecne).1 h
          · push Not at hlt
            have hτ₁u : τ₁ = Tr.len u := by
              have h1 : τ₁ < 1 - eps Tr st.C.img u := by linarith
              rw [hτ₁] at h1 ⊢
              rcases min_lt_iff.1 h1 with h | h
              · exact absurd h (lt_irrefl _)
              · exact min_eq_right h.le
            have h := elong_cost_ge_two_tau Tr hgame u huL hur G.x hint hτ0 plan hz hzm h2
            rw [← hrc] at h
            have := (ENNReal.ofReal_le_iff_le_toReal hrecne).1 h
            linarith
        obtain ⟨-, hcF', -, hF0⟩ := inv_cost hS hI'
        obtain ⟨-, -, -, -⟩ := inv_cost hS hI
        rw [hcost] at hcF'
        set A := (F (T.depth : ℝ) - cost S st) / lam S st with hA
        have hA' : (F (T.depth : ℝ) - cost S st') / lam S st' ≤ A - 1 := by
          rw [hcost]
          have hnum : 0 ≤ F (T.depth : ℝ) - (cost S st + C) := by linarith
          calc (F (T.depth : ℝ) - (cost S st + C)) / lam S st'
              ≤ (F (T.depth : ℝ) - (cost S st + C)) / lam S st :=
                div_le_div_of_nonneg_left hnum hLpos hLL
            _ = A - C / lam S st := by rw [hA]; field_simp; ring
            _ ≤ A - 1 := by
                have : 1 ≤ C / lam S st := by rw [le_div_iff₀ hLpos]; linarith
                linarith
        have hA'0 : 0 ≤ (F (T.depth : ℝ) - cost S st') / lam S st' := by
          rw [hcost]
          exact div_nonneg (by linarith) (hLpos.trans_le hLL).le
        have hApos : 0 < A := by linarith
        have h1 := Nat.ceil_mono hA'
        have h2' : ⌈A - 1⌉₊ = ⌈A⌉₊ - 1 := by
          have := Nat.ceil_sub_natCast A 1; rwa [Nat.cast_one] at this
        have h3 : 0 < ⌈A⌉₊ := Nat.ceil_pos.2 hApos
        show ⌈(F (T.depth : ℝ) - cost S st') / lam S st'⌉₊ < ⌈A⌉₊
        omega
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {T : ExpTree} {F : ℝ → ℝ}
theorem rstep_ok (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    {st : St k} {r : Fin k} (hI : Inv S T st) (hst : ¬ Free st r)
    (hexp : ¬ T.nodes ⊆ st.K.vis) : StepOK S T F r st (rstep S st r) := by
  unfold rstep
  by_cases h1 : st.C.slot r ≠ st.C.tgt r
  · rw [if_pos h1]; exact case_retarget hS hI hst h1
  rw [if_neg h1]; push Not at h1
  by_cases h2 : ∃ r', st.C.tgt r' = st.C.tgt r ∧ st.C.slot r' ≠ st.C.tgt r
  · rw [dif_pos h2]; exact case_swap hS hI hst h1 h2
  rw [dif_neg h2]
  have hsl : Slotted st r := by
    refine ⟨h1, fun r' hr' => ?_⟩
    by_contra hne; exact h2 ⟨r', hr', hne⟩
  have hJ : ∀ r', Committed st (st.C.tgt r) r' → (Jset st (st.C.tgt r)).Nonempty := by
    intro r' hc
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)⟩
  by_cases hh : st.C.ter (st.C.tgt r) = st.C.img (st.C.tgt r)
  · rw [if_pos hh]
    by_cases hc0 : (Jset st (st.C.tgt r)).card = 0
    · rw [if_pos hc0]
      refine case_del hS hI hst hsl (fun r' hc => ?_) hexp
      have := hJ r' hc; rw [← Finset.card_pos] at this; omega
    rw [if_neg hc0]
    by_cases hc1 : (Jset st (st.C.tgt r)).card = 1
    · rw [if_pos hc1]; exact case_shrink hS hI hst hsl hh hc1
    rw [if_neg hc1]; exact case_fork hS hI hst hsl hh (by omega)
  rw [if_neg hh]
  by_cases hcm : ∃ r', Committed st (st.C.tgt r) r'
  · rw [if_neg (not_not.2 hcm)]
    by_cases hre : st.C.tgt r = (gst S st.C.es).tree.root ∨
        1 ≤ eps (gst S st.C.es).tree st.C.img (st.C.tgt r)
    · rw [if_pos hre]; exact case_imgmove hS hI hst hsl hh hcm hre
    rw [if_neg hre]; push Not at hre
    exact case_elong hS hReg hI hst hsl hh hcm hre.1 hre.2
  · rw [if_pos hcm]; push Not at hcm; exact case_del hS hI hst hsl hcm hexp
theorem iter_succ (st : St k) (r : Fin k) (n : ℕ) :
    iter S st r (n + 1) = rstep S (iter S st r n) r := by
  unfold iter; rw [Function.iterate_succ_apply']
theorem pot_step {N : ℕ} {st st' : St k} {r : Fin k} (h : StepOK S T F r st st')
    (hP : POT S N st) : POT S N st' := by
  obtain ⟨-, hK, hpsi, -⟩ := h
  unfold POT at *; rw [hK]; linarith
theorem loop_inv (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    {st : St k} {r : Fin k} {N : ℕ} (hI : Inv S T st) (hP : POT S N st)
    (hexp : ¬ T.nodes ⊆ st.K.vis) :
    ∀ n, (∀ m < n, ¬ Free (iter S st r m) r) →
      Inv S T (iter S st r n) ∧ (iter S st r n).K = st.K ∧ POT S N (iter S st r n) ∧
      (∀ m < n, mu S T F (st.K.pos r) (iter S st r (m + 1)) <
        mu S T F (st.K.pos r) (iter S st r m) ∨ Free (iter S st r (m + 1)) r) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hI, rfl, hP, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hfree
    obtain ⟨hIn, hKn, hPn, hmu⟩ := ih (fun m hm => hfree m (by omega))
    have hstep := rstep_ok (F := F) hS hReg hIn (hfree n (by omega)) (by rw [hKn]; exact hexp)
    rw [iter_succ]
    refine ⟨hstep.1, hstep.2.1.trans hKn, pot_step hstep hPn, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact hmu m hm
    · rw [iter_succ]
      rcases hstep.2.2.2 with h | h
      · exact Or.inr h
      · left; rw [hKn] at h; exact h
theorem loop_free (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    {st : St k} {r : Fin k} {N : ℕ} (hI : Inv S T st) (hP : POT S N st)
    (hexp : ¬ T.nodes ⊆ st.K.vis) : ∃ n, Free (iter S st r n) r := by
  by_contra hno
  push Not at hno
  have hdec : ∀ n, mu S T F (st.K.pos r) (iter S st r (n + 1)) <
      mu S T F (st.K.pos r) (iter S st r n) := by
    intro n
    obtain ⟨-, -, -, h⟩ := loop_inv (F := F) hS hReg hI hP hexp (n + 1) (fun m _ => hno m)
    rcases h n (by omega) with h | h
    · exact h
    · exact absurd h (hno _)
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·))
    (fun n => mu S T F (st.K.pos r) (iter S st r n))
  exact hn (hdec n)
theorem resolve_ok (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    {st : St k} (r : Fin k) {N : ℕ} (hI : Inv S T st) (hP : POT S N st)
    (hexp : ¬ T.nodes ⊆ st.K.vis) :
    Free (resolve S st r) r ∧ Inv S T (resolve S st r) ∧ (resolve S st r).K = st.K ∧
      POT S N (resolve S st r) := by
  have hex := loop_free (F := F) hS hReg hI hP hexp (r := r)
  unfold resolve; rw [dif_pos hex]
  obtain ⟨h1, h2, h3, -⟩ := loop_inv (F := F) hS hReg hI hP hexp (Nat.find hex)
    (fun m hm => Nat.find_min hex hm)
  exact ⟨Nat.find_spec hex, h1, h2, h3⟩
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} (S : CTMStrategy k) (T : ExpTree)
theorem gst_nil : gst S [] = initState k := by
  simp [gst, recsOf, ctmRun_nil, finalState]
theorem init_leaves : (initState k).tree.leaves = {0} := by
  apply Finset.eq_singleton_iff_unique_mem.2
  constructor
  · unfold WTree.leaves
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    unfold WTree.children
    rw [Finset.filter_eq_empty_iff]
    intro w hw h
    exact h.1 (Finset.mem_singleton.1 hw)
  · intro v hv
    unfold WTree.leaves at hv
    exact Finset.mem_singleton.1 (Finset.mem_filter.1 hv).1
theorem inv_init (hk : 1 ≤ k) : Inv S T (initSt (T.deg [])) ∧ POT S 0 (initSt (T.deg [])) := by
  have hg : gst S (initSt (k := k) (T.deg [])).C.es = initState k := gst_nil S
  have hTc : Tc S (initSt (k := k) (T.deg [])) = (initState k).tree := by
    unfold Tc; rw [hg]
  have hxc : xc S (initSt (k := k) (T.deg [])) = (initState k).x := by
    unfold xc; rw [hg]
  have hV : (Tc S (initSt (k := k) (T.deg []))).V = {0} := by rw [hTc]; rfl
  have hroot : (Tc S (initSt (k := k) (T.deg []))).root = 0 := by rw [hTc]; rfl
  have hL : (Tc S (initSt (k := k) (T.deg []))).leaves = {0} := by rw [hTc]; exact init_leaves
  have heps : ∀ v ∈ (Tc S (initSt (k := k) (T.deg []))).V,
      eps (Tc S (initSt (k := k) (T.deg []))) (initSt (k := k) (T.deg [])).C.img v = 0 := by
    intro v hv; rw [hV, Finset.mem_singleton] at hv
    unfold eps; rw [if_pos (by rw [hv, hroot])]
  refine ⟨⟨⟨[], rfl, by simp⟩, hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha; rw [Finset.mem_singleton.1 ha]; exact T.root_mem
  · exact Finset.mem_singleton_self _
  · intro a ha b hb
    rw [Finset.mem_singleton.1 ha] at hb
    rw [List.prefix_nil.1 hb]; exact Finset.mem_singleton_self _
  · intro a ha; rw [Finset.mem_singleton.1 ha]
    show (if ([] : List ℕ) = [] then T.deg [] else 0) = T.deg []
    rw [if_pos rfl]
  · intro r; exact Finset.mem_singleton_self _
  · intro v _; exact Finset.mem_singleton_self _
  · intro v hv hvr; rw [hV, Finset.mem_singleton] at hv; exact absurd (hv.trans hroot.symm) hvr
  · intro v hv; rw [heps v hv]
  · intro v hv; rw [heps v hv]; norm_num
  · intro v hv h; exact absurd (heps v hv) h
  · intro u _; exact Finset.mem_singleton_self _
  · intro u _; exact List.prefix_refl _
  · intro u _; simp [initSt]
  · intro u hu w hw huw; rw [hL, Finset.mem_singleton] at hu hw; exact absurd (hu.trans hw.symm) huw
  · intro b hb _; rw [Finset.mem_singleton.1 hb]
    exact ⟨0, by rw [hL]; exact Finset.mem_singleton_self _, List.nil_prefix⟩
  · intro b hb _; rw [Finset.mem_singleton.1 hb]
    exact ⟨⟨0, hk⟩, List.nil_prefix, List.nil_prefix⟩
  · intro r; rw [hL]; exact Finset.mem_singleton_self _
  · intro r; rw [hL]; exact Finset.mem_singleton_self _
  · intro v; rw [hxc]
    simp only [cnt, initSt, initState]
    by_cases hv : v = 0
    · subst hv; simp
    · rw [if_neg hv]; simp [Ne.symm hv]
  · unfold POT Psi Phi Pd Qp cost
    have hq : ∑ u ∈ (Tc S (initSt (k := k) (T.deg []))).leaves,
        eps (Tc S (initSt (k := k) (T.deg []))) (initSt (k := k) (T.deg [])).C.img u *
          (xc S (initSt (k := k) (T.deg [])) u : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [heps u (leaves_subset hu), zero_mul]
    rw [hq]
    simp [initSt, rdist_self, recsOf, ctmRun_nil, playCost]
end
end CollectiveTreeExploration.Async.T21


namespace CollectiveTreeExploration.Async.T21
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async.MINLib
noncomputable section
variable {k : ℕ} {S : CTMStrategy k} {F : ℝ → ℝ} {T : ExpTree}
def Good (S : CTMStrategy k) (T : ExpTree) (N : ℕ) (est : ExpState k) : Prop :=
  (replay S (T.deg []) est.hist).K.pos = est.pos ∧
  (replay S (T.deg []) est.hist).K.vis = est.visited ∧
  Inv S T (replay S (T.deg []) est.hist) ∧ POT S N (replay S (T.deg []) est.hist)
theorem replay_snoc (d0 : ℕ) (hist : List (HistEntry k)) (e : HistEntry k) :
    replay S d0 (hist ++ [e]) = applyEntry (resolve S (replay S d0 hist) e.1) e := by
  unfold replay; rw [List.foldl_append]; rfl
theorem good_step (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    {N : ℕ} {est : ExpState k} (hG : Good S T N est) (hexp : ¬ T.nodes ⊆ est.visited)
    (i : Fin k) : ∃ est', expStep T (alg S) est i = some est' ∧ Good S T (N + 1) est' := by
  obtain ⟨hpos, hvis, hI, hP⟩ := hG
  set st := replay S (T.deg []) est.hist with hst
  have hexp' : ¬ T.nodes ⊆ st.K.vis := by rw [hvis]; exact hexp
  obtain ⟨hfree, hI1, hK1, hP1⟩ := resolve_ok (F := F) hS hReg i hI hP hexp'
  set st1 := resolve S st i with hst1
  obtain ⟨hleg, hI2, hP2⟩ := move_ok hI1 hP1 hfree
  have hA : alg S (T.deg []) est.hist i = chooseMove st1 i := rfl
  have ha : est.pos i = st1.K.pos i := by rw [hK1, hpos]
  set b := moveTarget (st1.K.pos i) (chooseMove st1 i) with hb
  refine ⟨⟨Function.update est.pos i b, est.hist ++ [(i, chooseMove st1 i, T.deg b)],
    insert b est.visited⟩, ?_, ?_⟩
  · unfold expStep
    rw [hA]
    rcases hmv : chooseMove st1 i with _ | j
    · rw [hmv] at hleg hb
      simp only [moveTarget] at hb
      simp only [ha, if_neg hleg, Option.map_some, hb]
    · rw [hmv] at hleg hb
      simp only [moveTarget] at hb
      simp only [ha, if_pos hleg, Option.map_some, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show (replay S (T.deg []) (est.hist ++ [(i, chooseMove st1 i, T.deg b)])).K.pos = _
      rw [replay_snoc]
      show Function.update st1.K.pos i b = _
      rw [hK1, hpos]
    · show (replay S (T.deg []) (est.hist ++ [(i, chooseMove st1 i, T.deg b)])).K.vis = _
      rw [replay_snoc]
      show insert b st1.K.vis = _
      rw [hK1, hvis]
    · show Inv S T (replay S (T.deg []) (est.hist ++ [(i, chooseMove st1 i, T.deg b)]))
      rw [replay_snoc]; exact hI2
    · show POT S (N + 1) (replay S (T.deg []) (est.hist ++ [(i, chooseMove st1 i, T.deg b)]))
      rw [replay_snoc]; exact hP2
theorem good_zero (hk : 1 ≤ k) : Good S T 0 (ExpState.init k) := by
  have h := inv_init S T hk
  exact ⟨rfl, rfl, h.1, h.2⟩
theorem good_all (hk : 1 ≤ k) (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l)
    (σ : ℕ → Fin k) : ∀ N est, expRun T (alg S) σ N = some est →
      (∀ M < N, ¬ ExploredBy (alg S) T σ M) → Good S T N est := by
  intro N
  induction N with
  | zero => intro est h _; simp only [expRun, Option.some.injEq] at h; subst h; exact good_zero hk
  | succ N ih =>
    intro est h hM
    simp only [expRun] at h
    rcases h0 : expRun T (alg S) σ N with _ | est0
    · rw [h0] at h; simp at h
    · rw [h0] at h
      simp only [Option.bind_some] at h
      have hG0 := ih est0 h0 (fun M hm => hM M (by omega))
      have hexp : ¬ T.nodes ⊆ est0.visited := fun hsub => hM N (by omega) ⟨est0, h0, hsub⟩
      obtain ⟨est', h1, h2⟩ := good_step hS hReg hG0 hexp (σ N)
      rw [h1] at h; cases h; exact h2
theorem visited_mono (σ : ℕ → Fin k) {M : ℕ} {e1 : ExpState k}
    (h1 : expRun T (alg S) σ M = some e1) : ∀ n e2, expRun T (alg S) σ (M + n) = some e2 →
      e1.visited ⊆ e2.visited := by
  intro n
  induction n with
  | zero => intro e2 h2; rw [Nat.add_zero, h1] at h2; cases h2; exact le_rfl
  | succ n ih =>
    intro e2 h2
    rw [← Nat.add_assoc] at h2
    simp only [expRun] at h2
    rcases h0 : expRun T (alg S) σ (M + n) with _ | e0
    · rw [h0] at h2; simp at h2
    · rw [h0] at h2
      simp only [Option.bind_some] at h2
      refine (ih e0 h0).trans ?_
      unfold expStep at h2
      simp only [Option.map_eq_some_iff] at h2
      obtain ⟨b, -, rfl⟩ := h2
      exact Finset.subset_insert _ _
theorem psi_nonneg (hS : MaintainsCost S F) {st : St k} (hI : Inv S T st) : 0 ≤ Psi S st := by
  unfold Psi Phi Pd Qp
  have h1 : 0 ≤ ∑ r, (rdist (st.K.pos r) (st.C.img (st.C.tgt r)) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h2 : 0 ≤ ∑ r, (rdist (st.C.img (st.C.tgt r)) (st.C.img (st.C.slot r)) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h3 : 0 ≤ ∑ u ∈ (Tc S st).leaves, eps (Tc S st) st.C.img u * (xc S st u : ℝ) :=
    Finset.sum_nonneg (fun u hu => mul_nonneg (hI.eps_nn u (leaves_subset hu)) (Nat.cast_nonneg _))
  linarith
theorem good_bound (hS : MaintainsCost S F) {N : ℕ} {est : ExpState k} (hG : Good S T N est) :
    (N : ℝ) ≤ 2 * (T.size : ℝ) - 2 + 3 * F (T.depth : ℝ) + k * (T.depth : ℝ) := by
  obtain ⟨-, -, hI, hP⟩ := hG
  set st := replay S (T.deg []) est.hist
  have hpsi := psi_nonneg hS hI
  obtain ⟨-, hc, -, -⟩ := inv_cost hS hI
  have hcard : (st.K.vis.card : ℝ) ≤ T.size := by
    exact_mod_cast Finset.card_le_card hI.vis_sub
  have hg := (inv_game hS.1 hI).1
  have h0 : (0 : ℕ) ∈ (Tc S st).V := by rw [← hI.root0]; exact root_mem hg
  have himg : ((st.C.img 0).length : ℝ) ≤ T.depth := by
    exact_mod_cast ExpTreeLemmas.length_le_depth T (hI.vis_sub (hI.img_vis 0 h0))
  unfold POT at hP
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith
theorem reduction_main (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ) (S : CTMStrategy k)
    (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l) :
    ∃ A : ExplorationAlgorithm k, LegalExploration A ∧ ∀ (T : ExpTree) (σ : ℕ → Fin k), ∃ N : ℕ,
      ExploredBy A T σ N ∧
        (N : ℝ) ≤ 2 * (T.size : ℝ) + 4 * F (T.depth : ℝ) + 20 * (k : ℝ) * (T.depth : ℝ) := by
  refine ⟨alg S, ?_, ?_⟩
  · intro T σ N est h hexp i
    have hG : Good S T N est := good_all hk hS hReg σ N est h (by
      intro M hM ⟨e1, he1, hsub⟩
      have := visited_mono σ he1 (N - M) est (by rw [Nat.add_sub_cancel' hM.le]; exact h)
      exact hexp (hsub.trans this))
    obtain ⟨est', h', -⟩ := good_step hS hReg hG hexp i
    rw [h']; simp
  · intro T σ
    have hF : 0 ≤ F (T.depth : ℝ) := hS.2 T.depth [] [] rfl (init_depth _ (Nat.cast_nonneg _))
      (by simp) |>.2
    have hex : ∃ N, ExploredBy (alg S) T σ N := by
      by_contra hno
      push Not at hno
      have hall : ∀ N, ∃ est, expRun T (alg S) σ N = some est ∧ Good S T N est := by
        intro N
        induction N with
        | zero => exact ⟨_, rfl, good_zero hk⟩
        | succ N ih =>
          obtain ⟨est, h, hG⟩ := ih
          have hexp : ¬ T.nodes ⊆ est.visited := fun hsub => hno N ⟨est, h, hsub⟩
          obtain ⟨est', h1, h2⟩ := good_step hS hReg hG hexp (σ N)
          exact ⟨est', by simp only [expRun, h, Option.bind_some, h1], h2⟩
      set B : ℝ := 2 * (T.size : ℝ) - 2 + 3 * F (T.depth : ℝ) + k * (T.depth : ℝ)
      obtain ⟨est, -, hG⟩ := hall (⌈B⌉₊ + 1)
      have := good_bound hS hG
      push_cast at this
      linarith [Nat.le_ceil B]
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    obtain ⟨est, h, -⟩ := Nat.find_spec hex
    have hG := good_all hk hS hReg σ _ est h (fun M hM => Nat.find_min hex hM)
    have := good_bound hS hG
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : (0 : ℝ) ≤ T.depth := Nat.cast_nonneg _
    nlinarith
end
end CollectiveTreeExploration.Async.T21


theorem solution (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ) (S : CollectiveTreeExploration.Async.CTMStrategy k)
    (hS : CollectiveTreeExploration.Async.MaintainsCost S F)
    (hReg : ∀ (past : List CollectiveTreeExploration.Async.Event) (st : CollectiveTreeExploration.Async.GState) (l : ℕ),
      CollectiveTreeExploration.Async.ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l) :
    ∃ A : CollectiveTreeExploration.Async.ExplorationAlgorithm k,
      CollectiveTreeExploration.Async.LegalExploration A ∧
      ∀ (T : CollectiveTreeExploration.Async.ExpTree) (σ : ℕ → Fin k), ∃ N : ℕ,
      CollectiveTreeExploration.Async.ExploredBy A T σ N ∧
        (N : ℝ) ≤ 2 * (T.size : ℝ) + 4 * F (T.depth : ℝ) + 20 * (k : ℝ) * (T.depth : ℝ) :=
  CollectiveTreeExploration.Async.T21.reduction_main k hk F S hS hReg
