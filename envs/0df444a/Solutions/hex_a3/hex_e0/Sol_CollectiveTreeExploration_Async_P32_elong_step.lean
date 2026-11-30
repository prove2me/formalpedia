-- Prove2me | solution 1 for CollectiveTreeExploration.Async.P32.elong_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:58.937759+00:00
-- url     : https://prove2.me/submissions/4885dd83-ea87-429e-bc1f-ce6999cd36d8

import Mathlib
import Theorems.hex_1c.hex_6e.Thm_CollectiveTreeExploration_Async_lemma_3_1
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Definitions.hex_c5.hex_07.Def_CollectiveTreeExploration_Async_WeightedTree
import Theorems.hex_0a.hex_d5.Thm_CollectiveTreeExploration_Async_lemma_3_5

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


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
noncomputable def sOf (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  match T.elongPhase k l x j with
  | some p => p.1
  | none => 0
noncomputable def xOf (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  match T.elongPhase k l x j with
  | some p => p.2
  | none => x
noncomputable def idx (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (t : ℝ) : ℕ :=
  if h : ∃ j, T.PhaseInForce k l x t j then Nat.find h else 0
section Ph
variable {T : WTree} {k l : ℕ} {x : ℕ → ℕ}
theorem phase_eq {j : ℕ} {s : ℝ} {z : ℕ → ℕ} (h : T.elongPhase k l x j = some (s, z)) :
    sOf T k l x j = s ∧ xOf T k l x j = z := by
  simp [sOf, xOf, h]
theorem phase_none_add {j : ℕ} (h : T.elongPhase k l x j = none) :
    ∀ n, T.elongPhase k l x (j + n) = none := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact elongPhase_succ_of_none ih
theorem phase_some_of_le {J j : ℕ} (hJ : T.elongPhase k l x J ≠ none) (hj : j ≤ J) :
    T.elongPhase k l x j = some (sOf T k l x j, xOf T k l x j) := by
  cases h : T.elongPhase k l x j with
  | none =>
    exfalso; apply hJ
    have := phase_none_add h (J - j)
    rwa [Nat.add_sub_cancel' hj] at this
  | some p => simp [sOf, xOf, h]
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hx : T.IsIntConfig k x)
include hk hT hl hlr hx
theorem start_lt {j : ℕ} {sj s' : ℝ} {xj x' : ℕ → ℕ}
    (hj : T.elongPhase k l x j = some (sj, xj)) (hj1 : T.elongPhase k l x (j + 1) = some (s', x')) :
    sj < s' := by
  obtain ⟨sj', xj', hj', hc, hs', -⟩ := elongPhase_succ_some hj1
  rw [hj] at hj'
  simp only [Option.some.injEq, Prod.mk.injEq] at hj'
  obtain ⟨rfl, rfl⟩ := hj'
  obtain ⟨hsj, -, hstj, -⟩ := phase_inv hk hT hl hlr hx j sj xj hj
  obtain ⟨hlt, -, -⟩ := next_phase hk hT hl hlr hsj hstj hc
  rw [hs']; exact hlt
theorem start_mono {i j : ℕ} (hJ : T.elongPhase k l x j ≠ none) (hij : i ≤ j) :
    sOf T k l x i ≤ sOf T k l x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih =>
    have hj1 := phase_some_of_le hJ (le_refl (j + 1))
    have hj := phase_some_of_le hJ (Nat.le_succ j)
    have := start_lt hk hT hl hlr hx hj hj1
    have hne : T.elongPhase k l x j ≠ none := by rw [hj]; simp
    exact (ih hne).trans this.le
theorem start_strict {i j : ℕ} (hJ : T.elongPhase k l x j ≠ none) (hij : i < j) :
    sOf T k l x i < sOf T k l x j := by
  have hj := phase_some_of_le hJ (le_refl j)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hj' := phase_some_of_le hJ (Nat.le_succ j')
  have hne : T.elongPhase k l x j' ≠ none := by rw [hj']; simp
  exact lt_of_le_of_lt (start_mono hk hT hl hlr hx hne (by omega)) (start_lt hk hT hl hlr hx hj' hj)
theorem start_nonneg (j : ℕ) : 0 ≤ sOf T k l x j := by
  cases h : T.elongPhase k l x j with
  | none => simp [sOf, h]
  | some p =>
    obtain ⟨s, z⟩ := p
    rw [(phase_eq h).1]; exact (phase_inv hk hT hl hlr hx j s z h).1
theorem inforce_iff {t : ℝ} {j : ℕ} :
    T.PhaseInForce k l x t j ↔ T.elongPhase k l x j ≠ none ∧ sOf T k l x j ≤ t ∧
      (T.elongPhase k l x (j + 1) ≠ none → t < sOf T k l x (j + 1)) := by
  constructor
  · rintro ⟨sj, xj, hj, hsj, hnext⟩
    refine ⟨by rw [hj]; simp, by rw [(phase_eq hj).1]; exact hsj, fun hne => ?_⟩
    have h1 := phase_some_of_le hne (le_refl _)
    exact hnext _ _ h1
  · rintro ⟨hne, hs, hnext⟩
    refine ⟨_, _, phase_some_of_le hne (le_refl j), hs, fun s' x' h' => ?_⟩
    have hne' : T.elongPhase k l x (j + 1) ≠ none := by rw [h']; simp
    have := hnext hne'
    rwa [(phase_eq h').1] at this
theorem inforce_unique {t : ℝ} {i j : ℕ} (hi : T.PhaseInForce k l x t i)
    (hj : T.PhaseInForce k l x t j) : i = j := by
  rw [inforce_iff hk hT hl hlr hx] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hne1 : T.elongPhase k l x (i + 1) ≠ none := by
      rw [phase_some_of_le hj.1 (by omega : i + 1 ≤ j)]; simp
    have := hi.2.2 hne1
    have := start_mono hk hT hl hlr hx hj.1 (by omega : i + 1 ≤ j)
    linarith [hj.2.1]
  · have hne1 : T.elongPhase k l x (j + 1) ≠ none := by
      rw [phase_some_of_le hi.1 (by omega : j + 1 ≤ i)]; simp
    have := hj.2.2 hne1
    have := start_mono hk hT hl hlr hx hi.1 (by omega : j + 1 ≤ i)
    linarith [hi.2.1]
theorem idx_spec {t : ℝ} (ht : 0 ≤ t) :
    T.PhaseInForce k l x t (idx T k l x t) ∧
      T.elongTrajectory k l x t = xOf T k l x (idx T k l x t) := by
  have hex := inforce_exists hk hT hl hlr hx ht
  have hid : idx T k l x t = Nat.find hex := by unfold idx; rw [dif_pos hex]
  have hsp := Nat.find_spec hex
  refine ⟨hid ▸ hsp, ?_⟩
  obtain ⟨sj, xj, hj, -, -⟩ := hsp
  unfold WTree.elongTrajectory
  rw [dif_pos hex, hj, hid, (phase_eq hj).2]
theorem idx_eq {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : T.PhaseInForce k l x t j) :
    idx T k l x t = j :=
  inforce_unique hk hT hl hlr hx (idx_spec hk hT hl hlr hx ht).1 hj
theorem idx_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : idx T k l x a ≤ idx T k l x b := by
  have hA := (inforce_iff hk hT hl hlr hx).1 (idx_spec hk hT hl hlr hx ha).1
  have hB := (inforce_iff hk hT hl hlr hx).1 (idx_spec hk hT hl hlr hx (ha.trans hab)).1
  by_contra hlt
  push Not at hlt
  have hne1 : T.elongPhase k l x (idx T k l x b + 1) ≠ none := by
    rw [phase_some_of_le hA.1 (by omega)]; simp
  have := hB.2.2 hne1
  have := start_mono hk hT hl hlr hx hA.1 (by omega : idx T k l x b + 1 ≤ idx T k l x a)
  linarith [hA.2.1]
theorem idx_zero : idx T k l x 0 = 0 := by
  apply idx_eq hk hT hl hlr hx (le_refl 0)
  rw [inforce_iff hk hT hl hlr hx]
  refine ⟨by rw [elongPhase_zero]; simp, ?_, fun hne => ?_⟩
  · rw [(phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)).1]
  · have := start_strict hk hT hl hlr hx hne (Nat.zero_lt_succ 0)
    rwa [(phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)).1] at this
theorem start_between {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {j : ℕ}
    (hj1 : idx T k l x a < j) (hj2 : j ≤ idx T k l x b) :
    a < sOf T k l x j ∧ sOf T k l x j ≤ b := by
  have hA := (inforce_iff hk hT hl hlr hx).1 (idx_spec hk hT hl hlr hx ha).1
  have hB := (inforce_iff hk hT hl hlr hx).1 (idx_spec hk hT hl hlr hx (ha.trans hab)).1
  constructor
  · have hne1 : T.elongPhase k l x (idx T k l x a + 1) ≠ none := by
      rw [phase_some_of_le hB.1 (by omega)]; simp
    have h1 := hA.2.2 hne1
    have h2 := start_mono hk hT hl hlr hx (phase_some_of_le hB.1 hj2 ▸ (by simp)) (show idx T k l x a + 1 ≤ j by omega)
    linarith
  · exact (start_mono hk hT hl hlr hx hB.1 hj2).trans hB.2.1
end Ph
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
section RepCost
variable {T : WTree} {k : ℕ}
noncomputable def potR (T : WTree) (y : ℕ → ℝ) (x : ℕ → ℕ) : ℝ :=
  8 * ∑ u ∈ T.V.erase T.root, T.len u *
    max (T.mass (WTree.toReal x) u - T.mass y u - 1 / 2) 0
theorem desc_root_eq' (hT : T.IsGameTree) {u : ℕ} (h : T.Desc T.root u) : u = T.root := by
  obtain ⟨n, hn⟩ := h; rw [← hn]; exact Function.iterate_fixed (par_root hT) n
theorem len_nonneg (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V.erase T.root) : 0 ≤ T.len u :=
  (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
theorem potR_nonneg (hT : T.IsGameTree) (y : ℕ → ℝ) (x : ℕ → ℕ) : 0 ≤ potR T y x := by
  unfold potR
  have : 0 ≤ ∑ u ∈ T.V.erase T.root, T.len u *
      max (T.mass (WTree.toReal x) u - T.mass y u - 1 / 2) 0 :=
    Finset.sum_nonneg (fun u hu => mul_nonneg (len_nonneg hT hu) (le_max_right _ _))
  linarith
theorem sum_moveOne (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (hxa : 1 ≤ x a) (S : Finset ℕ) :
    ∑ v ∈ S, ((WTree.moveOne x a b v : ℕ) : ℝ) =
      ∑ v ∈ S, (x v : ℝ) + (if b ∈ S then 1 else 0) - (if a ∈ S then 1 else 0) := by
  have h : ∀ v, ((WTree.moveOne x a b v : ℕ) : ℝ) =
      (x v : ℝ) + (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
    intro v
    rw [moveOne_apply x hab v]
    by_cases hvb : v = b
    · subst hvb; simp [Ne.symm hab]
    · by_cases hva : v = a
      · subst hva; simp [hvb]
        rw [Nat.cast_sub hxa]; simp
      · simp [hvb, hva]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
theorem mass_moveOne (x : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (hxa : 1 ≤ x a) (ha : a ∈ T.V)
    (hb : b ∈ T.V) (u : ℕ) :
    T.mass (WTree.toReal (WTree.moveOne x a b)) u =
      T.mass (WTree.toReal x) u + (if T.Desc b u then 1 else 0) - (if T.Desc a u then 1 else 0) := by
  unfold WTree.mass
  simp only [toReal_apply]
  rw [sum_moveOne x hab hxa]
  simp [Finset.mem_filter, ha, hb]
theorem step_ineq (hT : T.IsGameTree) {y : ℕ → ℝ} (hy0 : ∀ v, 0 ≤ y v) {w : ℕ → ℕ} {ℓ ℓ' v : ℕ}
    (hℓV : ℓ ∈ T.V) (hℓ'V : ℓ' ∈ T.V) (hne : ℓ ≠ ℓ') (hw1 : 1 ≤ w ℓ)
    (hdv : T.Desc ℓ v) (hdv' : T.Desc ℓ' v)
    (hP1 : ∀ u ∈ T.pathVerts ℓ v, (3 / 2 : ℝ) ≤ T.mass (WTree.toReal w) u - T.mass y u)
    (hP2 : ∀ u ∈ T.pathVerts ℓ' v, T.mass (WTree.toReal w) u < T.mass y u)
    (hd : T.dist ℓ' v ≤ 4 / 3 * T.dist ℓ v) :
    T.OT (WTree.toReal w) (WTree.toReal (WTree.moveOne w ℓ ℓ')) + potR T y (WTree.moveOne w ℓ ℓ') ≤
      potR T y w := by
  have hvV : v ∈ T.V := desc_mem hT hℓV hdv
  have hdisj : ∀ u, u ∈ T.pathVerts ℓ v → u ∉ T.pathVerts ℓ' v := by
    intro u h1 h2
    have := hP1 u h1; have := hP2 u h2; linarith
  have cls1 : ∀ u, T.Desc ℓ u → ¬ T.Desc ℓ' u → u ∈ T.pathVerts ℓ v := by
    intro u h1 h2
    rcases desc_chain h1 hdv with h | h
    · rw [mem_pathVerts]
      refine ⟨desc_mem hT hℓV h1, h1, h, ?_⟩
      rintro rfl; exact h2 hdv'
    · exact absurd (desc_trans hdv' h) h2
  have cls2 : ∀ u, T.Desc ℓ' u → ¬ T.Desc ℓ u → u ∈ T.pathVerts ℓ' v := by
    intro u h1 h2
    rcases desc_chain h1 hdv' with h | h
    · rw [mem_pathVerts]
      refine ⟨desc_mem hT hℓ'V h1, h1, h, ?_⟩
      rintro rfl; exact h2 hdv
    · exact absurd (desc_trans hdv h) h2
  have p1d : ∀ u ∈ T.pathVerts ℓ v, T.Desc ℓ u ∧ ¬ T.Desc ℓ' u := by
    intro u hu
    refine ⟨(mem_pathVerts.1 hu).2.1, fun h => hdisj u hu ?_⟩
    rw [mem_pathVerts] at hu ⊢
    exact ⟨hu.1, h, hu.2.2.1, hu.2.2.2⟩
  have p2d : ∀ u ∈ T.pathVerts ℓ' v, T.Desc ℓ' u ∧ ¬ T.Desc ℓ u := by
    intro u hu
    refine ⟨(mem_pathVerts.1 hu).2.1, fun h => hdisj u ?_ hu⟩
    rw [mem_pathVerts] at hu ⊢
    exact ⟨hu.1, h, hu.2.2.1, hu.2.2.2⟩
  have hsub : ∀ {a}, T.pathVerts a v ⊆ T.V.erase T.root := by
    intro a u hu
    rw [mem_pathVerts] at hu
    refine Finset.mem_erase.2 ⟨?_, hu.1⟩
    rintro rfl
    exact hu.2.2.2 (desc_root_eq' hT hu.2.2.1).symm
  set E := T.V.erase T.root
  set c : ℕ → ℝ := fun u => (if u ∈ T.pathVerts ℓ v then -7 else 0) +
    (if u ∈ T.pathVerts ℓ' v then 5 else 0) with hc
  have hpt : ∀ u ∈ E, T.len u * |T.mass (WTree.toReal w) u -
        T.mass (WTree.toReal (WTree.moveOne w ℓ ℓ')) u| +
      8 * (T.len u * max (T.mass (WTree.toReal (WTree.moveOne w ℓ ℓ')) u - T.mass y u - 1 / 2) 0) ≤
      8 * (T.len u * max (T.mass (WTree.toReal w) u - T.mass y u - 1 / 2) 0) + T.len u * c u := by
    intro u hu
    have hl0 := len_nonneg hT hu
    rw [mass_moveOne w hne hw1 hℓV hℓ'V u]
    set e := T.mass (WTree.toReal w) u
    by_cases h1 : u ∈ T.pathVerts ℓ v
    · obtain ⟨d1, d2⟩ := p1d u h1
      have hn2 : u ∉ T.pathVerts ℓ' v := hdisj u h1
      have he := hP1 u h1
      simp only [hc, if_pos h1, if_neg hn2, if_pos d1, if_neg d2]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      rw [show e - (e + 0 - 1) = 1 by ring, abs_one]
      nlinarith
    · by_cases h2 : u ∈ T.pathVerts ℓ' v
      · obtain ⟨d1, d2⟩ := p2d u h2
        have he := hP2 u h2
        simp only [hc, if_neg h1, if_pos h2, if_pos d1, if_neg d2]
        rw [max_eq_right (show e - T.mass y u - 1 / 2 ≤ 0 by linarith)]
        rw [show e - (e + 1 - 0) = -1 by ring, abs_neg, abs_one]
        have : max (e + 1 - 0 - T.mass y u - 1 / 2) 0 ≤ 1 / 2 :=
          max_le (by linarith) (by norm_num)
        nlinarith
      · have hiff : T.Desc ℓ u ↔ T.Desc ℓ' u := by
          constructor
          · intro h; by_contra h'; exact h1 (cls1 u h h')
          · intro h; by_contra h'; exact h2 (cls2 u h h')
        simp only [hc, if_neg h1, if_neg h2]
        by_cases hd1 : T.Desc ℓ u
        · rw [if_pos hd1, if_pos (hiff.1 hd1)]
          rw [show e + 1 - 1 = e by ring, sub_self, abs_zero]; ring_nf; rfl
        · rw [if_neg hd1, if_neg (fun h => hd1 (hiff.2 h))]
          rw [show e + 0 - 0 = e by ring, sub_self, abs_zero]; ring_nf; rfl
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcs : ∑ u ∈ E, T.len u * c u = -7 * T.dist ℓ v + 5 * T.dist ℓ' v := by
    simp only [hc, mul_add, Finset.sum_add_distrib]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub,
      Finset.inter_eq_right.2 hsub]
    unfold WTree.dist
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro u _ <;> ring
  have hd1 : 0 ≤ T.dist ℓ v := by
    unfold WTree.dist
    exact Finset.sum_nonneg (fun u hu => len_nonneg hT (hsub hu))
  unfold potR WTree.OT
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [hcs] at hsum
  linarith
end RepCost
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
section RepSol
variable {T : WTree} {k : ℕ}
theorem transferCost_append (x : ℕ → ℕ) (zs : List (ℕ → ℕ)) (z : ℕ → ℕ) :
    T.transferCost x (zs ++ [z]) =
      T.transferCost x zs + ENNReal.ofReal (T.OT (WTree.toReal (responseEnd x zs)) (WTree.toReal z)) := by
  induction zs generalizing x with
  | nil => simp [WTree.transferCost, responseEnd_nil]
  | cons a zs ih =>
    simp only [List.cons_append, WTree.transferCost]
    rw [ih a, responseEnd_cons, add_assoc]
theorem repairTrace_succ_inv {y : ℕ → ℝ} {x : ℕ → ℕ} {n : ℕ} {zs' : List (ℕ → ℕ)}
    (h : T.repairTrace y x (n + 1) = some zs') :
    ∃ zs z, T.repairTrace y x n = some zs ∧ T.repairStep y (responseEnd x zs) = some z ∧
      zs' = zs ++ [z] := by
  simp only [WTree.repairTrace] at h
  cases h1 : T.repairTrace y x n with
  | none => rw [h1] at h; simp at h
  | some zs =>
    rw [h1] at h
    cases h2 : T.repairStep y (responseEnd x zs) with
    | none => simp [h2] at h
    | some z =>
      simp [h2] at h
      exact ⟨zs, z, rfl, h2, h.symm⟩
theorem OT_self (w : ℕ → ℝ) : T.OT w w = 0 := by
  unfold WTree.OT; simp
theorem repair_amortized (hk : 2 ≤ k) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    ∀ n zs, T.repairTrace (T.fracMin k) x n = some zs →
      T.IsIntConfig k (responseEnd x zs) ∧
      T.transferCost x zs + ENNReal.ofReal (potR T (T.fracMin k) (responseEnd x zs)) ≤
        ENNReal.ofReal (potR T (T.fracMin k) x) := by
  set y := T.fracMin k with hydef
  have hyF : T.IsFracConfig k y := fracMin_isFrac hk hT
  obtain ⟨-, -, hI0, hst0, -⟩ := repair_spec hT hyF hx
  have hInv : T.InvI (T.repairAll y x) y := by
    intro ℓ hℓ
    refine ⟨hy ℓ hℓ, hI0.2.1 ℓ hℓ, ?_⟩
    exact (overloaded_empty_iff.1 hst0) ℓ hℓ
  have L35 := lemma_3_5 k hk T hT (T.repairAll y x) hI0 hInv
  intro n
  induction n with
  | zero =>
    intro zs h
    simp only [WTree.repairTrace, Option.some.injEq] at h
    subst h
    simp [WTree.transferCost, responseEnd_nil, hx]
  | succ n ih =>
    intro zs' h
    obtain ⟨zs, z, h1, h2, rfl⟩ := repairTrace_succ_inv h
    obtain ⟨hw, hcost⟩ := ih zs h1
    set w := responseEnd x zs with hwdef
    rw [responseEnd_append, transferCost_append]
    by_cases hs : T.overloadedLeaves y w = ∅
    · rw [repairStep_stable hs] at h2
      have hz : z = w := (Option.some.inj h2).symm
      subst hz
      refine ⟨hw, ?_⟩
      rw [OT_self, ENNReal.ofReal_zero, add_zero]; exact hcost
    · have hne : (T.overloadedLeaves y w).Nonempty := Finset.nonempty_iff_ne_empty.2 hs
      obtain ⟨ℓ, ℓ', v, hℓ, hℓ', hlt, hneq, hvV, hdv, hdv', hP1, hP2, hstep⟩ :=
        repairStep_move hT hyF hw hne
      rw [hstep] at h2
      have hz : z = WTree.moveOne w ℓ ℓ' := (Option.some.inj h2).symm
      subst hz
      have hℓL := (mem_overloaded.1 hℓ).1
      have h2l := two_le_of_overloaded hyF.2.1 hℓ
      have hℓV := leaves_subset hℓL
      have hℓ'V := leaves_subset hℓ'
      refine ⟨moveOne_isInt hw hneq hℓL hℓ' h2l, ?_⟩
      have hℓv : ℓ ≠ v := by
        rintro rfl
        exact hneq (desc_leaf hT hℓL hℓ'V hdv').symm
      have hℓr : ℓ ≠ T.root := by
        rintro rfl; exact hℓv (desc_root_eq' hT hdv).symm
      have hd1pos : 0 < T.dist ℓ v := by
        unfold WTree.dist
        have hmem : ℓ ∈ T.pathVerts ℓ v := mem_pathVerts.2 ⟨hℓV, desc_refl ℓ, hdv, hℓv⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have := len_pos hT hℓV hℓr
        have : 0 ≤ ∑ u ∈ (T.pathVerts ℓ v).erase ℓ, T.len u := by
          apply Finset.sum_nonneg
          intro u hu
          have hu' := mem_pathVerts.1 (Finset.mem_of_mem_erase hu)
          apply (len_pos hT hu'.1 _).le
          rintro rfl; exact hu'.2.2.2 (desc_root_eq' hT hu'.2.2.1).symm
        linarith
      have hr := L35 v hvV ℓ (mem_leavesBelow.2 ⟨hℓL, hdv⟩) ℓ' (mem_leavesBelow.2 ⟨hℓ', hdv'⟩) hneq
      rw [div_le_iff₀ hd1pos] at hr
      have hineq := step_ineq hT hyF.2.1 hℓV hℓ'V hneq (by omega) hdv hdv' hP1 hP2 (by linarith)
      have hOT0 : 0 ≤ T.OT (WTree.toReal w) (WTree.toReal (WTree.moveOne w ℓ ℓ')) := by
        unfold WTree.OT
        exact Finset.sum_nonneg (fun u hu => mul_nonneg (len_nonneg hT hu) (abs_nonneg _))
      have hp0 := potR_nonneg hT y (WTree.moveOne w ℓ ℓ')
      calc T.transferCost x zs + ENNReal.ofReal (T.OT (WTree.toReal w)
              (WTree.toReal (WTree.moveOne w ℓ ℓ'))) +
            ENNReal.ofReal (potR T y (WTree.moveOne w ℓ ℓ'))
          = T.transferCost x zs + ENNReal.ofReal (T.OT (WTree.toReal w)
              (WTree.toReal (WTree.moveOne w ℓ ℓ')) + potR T y (WTree.moveOne w ℓ ℓ')) := by
            rw [ENNReal.ofReal_add hOT0 hp0, add_assoc]
        _ ≤ T.transferCost x zs + ENNReal.ofReal (potR T y w) := by
            gcongr
        _ ≤ ENNReal.ofReal (potR T y x) := hcost
end RepSol
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
section ElOT
variable {T : WTree} {k l : ℕ}
theorem OT_nonneg (hT : T.IsGameTree) (a b : ℕ → ℝ) : 0 ≤ T.OT a b := by
  unfold WTree.OT
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (len_nonneg hT hu) (abs_nonneg _))
theorem OT_triangle (hT : T.IsGameTree) (a b c : ℕ → ℝ) : T.OT a c ≤ T.OT a b + T.OT b c := by
  unfold WTree.OT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (len_nonneg hT hu)
  exact abs_sub_le _ _ _
theorem elongAt_len (s : ℝ) (u : ℕ) :
    (T.elongAt l s).len u = if u = l then T.len l + s else T.len u := by
  rw [elongAt_eq]; unfold WTree.setLen
  by_cases h : u = l
  · subst h; simp
  · simp [h]
theorem elongAt_OT_mono (hT : T.IsGameTree) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (a b : ℕ → ℝ) :
    (T.elongAt l s).OT a b ≤ (T.elongAt l t).OT a b := by
  unfold WTree.OT
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [elongAt_len, elongAt_len]
  split_ifs <;> linarith
theorem OT_le_transferCost (hT : T.IsGameTree) (x : ℕ → ℕ) (zs : List (ℕ → ℕ)) :
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (responseEnd x zs))) ≤
      T.transferCost x zs := by
  induction zs generalizing x with
  | nil => simp [responseEnd_nil, OT_self]
  | cons z zs ih =>
    rw [responseEnd_cons, WTree.transferCost]
    calc ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (responseEnd z zs)))
        ≤ ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal z) +
            T.OT (WTree.toReal z) (WTree.toReal (responseEnd z zs))) :=
          ENNReal.ofReal_le_ofReal (OT_triangle hT _ _ _)
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (OT_nonneg hT _ _) (OT_nonneg hT _ _)]
          gcongr
          exact ih z
theorem repair_real (hk : 2 ≤ k) {T' : WTree} (hT' : T'.IsGameTree) (x : ℕ → ℕ)
    (hx : T'.IsIntConfig k x) (hy : ∀ ℓ ∈ T'.leaves, (1 / 2 : ℝ) ≤ T'.fracMin k ℓ) :
    T'.OT (WTree.toReal x) (WTree.toReal (T'.repairMin k x)) +
        potR T' (T'.fracMin k) (T'.repairMin k x) ≤ potR T' (T'.fracMin k) x := by
  obtain ⟨n, hn, -⟩ := repair_spec hT' (fracMin_isFrac hk hT') hx
  have h := (repair_amortized hk hT' x hx hy n _ hn).2
  have h2 := OT_le_transferCost hT' x (T'.repairMoves (T'.fracMin k) x)
  have h3 : ENNReal.ofReal (T'.OT (WTree.toReal x) (WTree.toReal (T'.repairMin k x))) +
      ENNReal.ofReal (potR T' (T'.fracMin k) (T'.repairMin k x)) ≤
      ENNReal.ofReal (potR T' (T'.fracMin k) x) := by
    unfold WTree.repairMin WTree.repairAll
    exact le_trans (by gcongr) h
  rw [← ENNReal.ofReal_add (OT_nonneg hT' _ _) (potR_nonneg hT' _ _),
    ENNReal.ofReal_le_ofReal_iff (potR_nonneg hT' _ _)] at h3
  exact h3
theorem max_sub_le (a b : ℝ) : max a 0 - max b 0 ≤ |a - b| :=
  (le_abs_self _).trans (abs_max_sub_max_le_abs a b 0)
theorem pot_growth (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ys yt : ℕ → ℝ) (z : ℕ → ℕ) :
    potR (T.elongAt l t) yt z ≤ potR (T.elongAt l s) ys z + 8 * (T.elongAt l s).OT ys yt +
      8 * ((t - s) * max (T.mass (WTree.toReal z) l - T.mass yt l - 1 / 2) 0) := by
  have hlE : l ∈ T.V.erase T.root := Finset.mem_erase.2 ⟨hlr, leaves_subset hl⟩
  have hpt : ∀ u ∈ T.V.erase T.root,
      (T.elongAt l t).len u * max (T.mass (WTree.toReal z) u - T.mass yt u - 1 / 2) 0 ≤
        (T.elongAt l s).len u * max (T.mass (WTree.toReal z) u - T.mass ys u - 1 / 2) 0 +
        (T.elongAt l s).len u * |T.mass ys u - T.mass yt u| +
        (if u = l then (t - s) * max (T.mass (WTree.toReal z) l - T.mass yt l - 1 / 2) 0 else 0) := by
    intro u hu
    have hl0 := len_nonneg hT hu
    have hm := max_sub_le (T.mass (WTree.toReal z) u - T.mass yt u - 1 / 2)
      (T.mass (WTree.toReal z) u - T.mass ys u - 1 / 2)
    have hab : |T.mass (WTree.toReal z) u - T.mass yt u - 1 / 2 -
        (T.mass (WTree.toReal z) u - T.mass ys u - 1 / 2)| = |T.mass ys u - T.mass yt u| := by
      congr 1; ring
    rw [hab] at hm
    rw [elongAt_len, elongAt_len]
    by_cases hul : u = l
    · subst hul
      simp only [if_true]
      have hl0' : 0 ≤ T.len u + s := by linarith
      have h1 := mul_le_mul_of_nonneg_left hm hl0'
      nlinarith [le_max_right (T.mass (WTree.toReal z) u - T.mass yt u - 1 / 2) 0]
    · simp only [hul, if_false, add_zero]
      have h1 := mul_le_mul_of_nonneg_left hm hl0
      nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' _ l, if_pos hlE] at hsum
  unfold potR WTree.OT
  have hm : ∀ r : ℝ, (T.elongAt l r).mass = T.mass := fun r => rfl
  simp only [hm]
  show 8 * ∑ u ∈ T.V.erase T.root, _ ≤ 8 * ∑ u ∈ T.V.erase T.root, _ + 8 * ∑ u ∈ T.V.erase T.root, _ + _
  linarith
end ElOT
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
theorem fin_telescope : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope n (fun i => g i.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring
noncomputable def Xp (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  if j = 0 then x else xOf T k l x (j - 1)
noncomputable def Cj (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  (T.elongAt l (sOf T k l x j)).OT (WTree.toReal (Xp T k l x j)) (WTree.toReal (xOf T k l x j))
noncomputable def Psi (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (idx T k l x t + 1), Cj T k l x j
section Var
variable {T : WTree} {k l : ℕ} {x : ℕ → ℕ}
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hx : T.IsIntConfig k x)
include hk hT hl hlr hx
theorem Cj_nonneg (j : ℕ) : 0 ≤ Cj T k l x j :=
  OT_nonneg (isGameTree_elongAt hT (start_nonneg hk hT hl hlr hx j)) _ _
theorem chain {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ q, idx T k l x a ≤ q → q ≤ idx T k l x b →
      (T.elongAt l a).OT (WTree.toReal (xOf T k l x (idx T k l x a)))
        (WTree.toReal (xOf T k l x q)) ≤
        ∑ j ∈ Finset.Ico (idx T k l x a + 1) (q + 1), Cj T k l x j := by
  intro q hq
  have hTa := isGameTree_elongAt (l := l) hT ha
  induction q, hq using Nat.le_induction with
  | base => intro _; simp [OT_self]
  | succ q hq ih =>
    intro hqb
    have h1 := ih (by omega)
    have hsb := start_between hk hT hl hlr hx ha hab (j := q + 1) (by omega) hqb
    have h2 : (T.elongAt l a).OT (WTree.toReal (xOf T k l x q)) (WTree.toReal (xOf T k l x (q + 1)))
        ≤ Cj T k l x (q + 1) := by
      unfold Cj Xp
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      exact elongAt_OT_mono hT ha hsb.1.le _ _
    rw [Finset.sum_Ico_succ_top (by omega)]
    linarith [OT_triangle hTa (WTree.toReal (xOf T k l x (idx T k l x a)))
      (WTree.toReal (xOf T k l x q)) (WTree.toReal (xOf T k l x (q + 1)))]
theorem Psi_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (T.elongAt l a).OT (WTree.toReal (T.elongTrajectory k l x a))
      (WTree.toReal (T.elongTrajectory k l x b)) ≤ Psi T k l x b - Psi T k l x a := by
  rw [(idx_spec hk hT hl hlr hx ha).2, (idx_spec hk hT hl hlr hx (ha.trans hab)).2]
  have hm := idx_mono hk hT hl hlr hx ha hab
  have := chain hk hT hl hlr hx ha hab (idx T k l x b) hm le_rfl
  unfold Psi
  rw [← Finset.sum_range_add_sum_Ico _ (show idx T k l x a + 1 ≤ idx T k l x b + 1 by omega)]
  linarith
theorem Psi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Psi T k l x a ≤ Psi T k l x b := by
  have := Psi_diff hk hT hl hlr hx ha hab
  have := OT_nonneg (isGameTree_elongAt (l := l) hT ha) (WTree.toReal (T.elongTrajectory k l x a))
      (WTree.toReal (T.elongTrajectory k l x b))
  linarith
theorem var_traj_le {τ : ℝ} (hτ : 0 ≤ τ) :
    T.variation l τ (fun s => WTree.toReal (T.elongTrajectory k l x s)) ≤
      ENNReal.ofReal (Psi T k l x τ - Psi T k l x 0) := by
  unfold WTree.variation
  refine iSup_le fun n => iSup_le fun s => iSup_le fun ⟨hmono, h0, hlast⟩ => ?_
  have hs0 : ∀ i, 0 ≤ s i := fun i => h0 ▸ hmono (Fin.zero_le i)
  have hsτ : ∀ i, s i ≤ τ := fun i => hlast ▸ hmono (Fin.le_last i)
  calc ∑ i : Fin n, ENNReal.ofReal ((T.elongAt l (s i.castSucc)).OT
          (WTree.toReal (T.elongTrajectory k l x (s i.castSucc)))
          (WTree.toReal (T.elongTrajectory k l x (s i.succ))))
      ≤ ∑ i : Fin n, ENNReal.ofReal (Psi T k l x (s i.succ) - Psi T k l x (s i.castSucc)) := by
        apply Finset.sum_le_sum
        intro i _
        apply ENNReal.ofReal_le_ofReal
        exact Psi_diff hk hT hl hlr hx (hs0 _) (hmono (Fin.castSucc_le_succ i))
    _ = ENNReal.ofReal (∑ i : Fin n, (Psi T k l x (s i.succ) - Psi T k l x (s i.castSucc))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        linarith [Psi_mono hk hT hl hlr hx (hs0 i.castSucc) (hmono (Fin.castSucc_le_succ i))]
    _ = ENNReal.ofReal (Psi T k l x τ - Psi T k l x 0) := by
        rw [fin_telescope n (fun i => Psi T k l x (s i)), hlast, h0]
end Var
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open MeasureTheory
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
section Step
variable {T : WTree} {k l : ℕ} {x : ℕ → ℕ}
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hx : T.IsIntConfig k x)
include hk hT hl hlr hx
theorem traj_neg {s : ℝ} (hs : s < 0) : T.elongTrajectory k l x s = fun _ => 0 := by
  unfold WTree.elongTrajectory
  rw [dif_neg]
  rintro ⟨j, sj, xj, hj, hsj, -⟩
  have := (phase_inv hk hT hl hlr hx j sj xj hj).1
  linarith
theorem traj_measurable (v : ℕ) : Measurable (fun s : ℝ => T.elongTrajectory k l x s v) := by
  set N : ℝ → ℕ := fun s => if 0 ≤ s then idx T k l x s else 0 with hN
  have hNm : Monotone N := by
    intro a b hab
    simp only [hN]
    by_cases ha : 0 ≤ a
    · rw [if_pos ha, if_pos (ha.trans hab)]; exact idx_mono hk hT hl hlr hx ha hab
    · rw [if_neg ha]; exact Nat.zero_le _
  have heq : (fun s : ℝ => T.elongTrajectory k l x s v) =
      fun s => if 0 ≤ s then xOf T k l x (N s) v else 0 := by
    funext s
    by_cases hs : 0 ≤ s
    · simp only [hN, if_pos hs]; rw [(idx_spec hk hT hl hlr hx hs).2]
    · rw [if_neg hs, traj_neg hk hT hl hlr hx (lt_of_not_ge hs)]
  rw [heq]
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := fun n => xOf T k l x n v)).comp hNm.measurable
end Step
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open MeasureTheory
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
section Step2
variable {T : WTree} {k l : ℕ} {x : ℕ → ℕ}
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hx : T.IsIntConfig k x)
include hk hT hl hlr hx
theorem stable_at {s : ℝ} (hs : 0 ≤ s) :
    ((T.elongTrajectory k l x s l : ℕ) : ℝ) < (T.elongAt l s).fracMin k l + 3 / 2 :=
  (overloaded_empty_iff.1 (elong_traj hk hT hl hlr hx hs).2) l hl
theorem ylb (hI : T.InvI x (T.fracMin k)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hplan : ∀ s ∈ Set.Ico 0 τ, 2 ≤ T.elongTrajectory k l x s l) :
    ∀ s ∈ Set.Icc 0 τ, ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k ℓ := by
  have hmono := elong_mono hk hT hl hlr
  have hy0 : ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l := by
    intro s hs
    have h1 := stable_at hk hT hl hlr hx hs.1
    have h2 : (2 : ℝ) ≤ (T.elongTrajectory k l x s l : ℝ) := by exact_mod_cast hplan s hs
    linarith
  have hyl : ∀ s ∈ Set.Icc 0 τ, (1 / 2 : ℝ) ≤ (T.elongAt l s).fracMin k l := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with he | he
    · subst he
      rcases eq_or_lt_of_le hτ with h0 | h0
      · rw [← h0, elongAt_zero]; exact (hI l hl).1
      · have hc := (hmono.2.2 l s hτ).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s))
        apply ge_of_tendsto hc
        filter_upwards [Ioo_mem_nhdsLT h0] with u hu
        exact hy0 u ⟨hu.1.le, hu.2⟩
    · exact hy0 s ⟨hs.1, he⟩
  intro s hs ℓ hℓ
  by_cases hℓl : ℓ = l
  · rw [hℓl]; exact hyl s hs
  · have := hmono.1 0 s (le_refl 0) hs.1 ℓ hℓ hℓl
    rw [elongAt_zero] at this
    linarith [(hI ℓ hℓ).1]
theorem phase_rep (j : ℕ) (hj : T.elongPhase k l x j ≠ none) :
    xOf T k l x j = (T.elongAt l (sOf T k l x j)).repairMin k (Xp T k l x j) := by
  cases j with
  | zero =>
    have h0 := phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)
    rw [h0.1, h0.2]; simp [Xp]
  | succ i =>
    have h1 := phase_some_of_le hj (le_refl (i + 1))
    obtain ⟨sj, xj, hi, -, -, hx'⟩ := elongPhase_succ_some h1
    have hi' := phase_some_of_le hj (Nat.le_succ i)
    rw [hi'] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    simp only [Xp, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    exact hx'
theorem Xp_isInt (j : ℕ) (hj : T.elongPhase k l x j ≠ none) : T.IsIntConfig k (Xp T k l x j) := by
  cases j with
  | zero => simpa [Xp] using hx
  | succ i =>
    simp only [Xp, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have hi := phase_some_of_le hj (Nat.le_succ i)
    exact (phase_inv hk hT hl hlr hx i _ _ hi).2.1
end Step2
end CollectiveTreeExploration.Async.P32H


namespace CollectiveTreeExploration.Async.P32H
open scoped BigOperators ENNReal
open Classical
open MeasureTheory
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
noncomputable def eOf (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (τ : ℝ) (j : ℕ) : ℝ :=
  if j < idx T k l x τ then sOf T k l x (j + 1) else τ
noncomputable def yOf (T : WTree) (k l : ℕ) (s : ℝ) : ℕ → ℝ := (T.elongAt l s).fracMin k
noncomputable def Gj (T : WTree) (k l : ℕ) (x : ℕ → ℕ) (τ : ℝ) (j : ℕ) : ℝ :=
  8 * (T.elongAt l (sOf T k l x j)).OT (yOf T k l (sOf T k l x j)) (yOf T k l (eOf T k l x τ j)) +
    8 * (eOf T k l x τ j - sOf T k l x j)
section Step3
variable {T : WTree} {k l : ℕ} {x : ℕ → ℕ}
variable (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves) (hlr : l ≠ T.root)
  (hx : T.IsIntConfig k x) {τ : ℝ} (hτ : 0 ≤ τ) (hI : T.InvI x (T.fracMin k))
  (hplan : ∀ s ∈ Set.Ico 0 τ, 2 ≤ T.elongTrajectory k l x s l)
include hk hT hl hlr hx hτ hI hplan
theorem J_facts : T.elongPhase k l x (idx T k l x τ) ≠ none ∧ sOf T k l x (idx T k l x τ) ≤ τ ∧
    T.elongTrajectory k l x τ = xOf T k l x (idx T k l x τ) := by
  obtain ⟨h1, h2⟩ := idx_spec hk hT hl hlr hx hτ
  have := (inforce_iff hk hT hl hlr hx).1 h1
  exact ⟨this.1, this.2.1, h2⟩
theorem j_facts {j : ℕ} (hj : j ≤ idx T k l x τ) :
    T.elongPhase k l x j ≠ none ∧ 0 ≤ sOf T k l x j ∧ sOf T k l x j ≤ τ := by
  obtain ⟨hJ, hsJ, -⟩ := J_facts hk hT hl hlr hx hτ hI hplan
  refine ⟨by rw [phase_some_of_le hJ hj]; simp, start_nonneg hk hT hl hlr hx j, ?_⟩
  exact (start_mono hk hT hl hlr hx hJ hj).trans hsJ
theorem e_facts {j : ℕ} (hj : j ≤ idx T k l x τ) :
    sOf T k l x j ≤ eOf T k l x τ j ∧ eOf T k l x τ j ≤ τ := by
  unfold eOf
  split_ifs with h
  · obtain ⟨hne, -, h2⟩ := j_facts hk hT hl hlr hx hτ hI hplan (show j + 1 ≤ idx T k l x τ by omega)
    exact ⟨start_mono hk hT hl hlr hx hne (Nat.le_succ j), h2⟩
  · exact ⟨(j_facts hk hT hl hlr hx hτ hI hplan hj).2.2, le_rfl⟩
theorem repair_j {j : ℕ} (hj : j ≤ idx T k l x τ) :
    Cj T k l x j + potR (T.elongAt l (sOf T k l x j)) (yOf T k l (sOf T k l x j)) (xOf T k l x j) ≤
      potR (T.elongAt l (sOf T k l x j)) (yOf T k l (sOf T k l x j)) (Xp T k l x j) := by
  obtain ⟨hne, hs0, hsτ⟩ := j_facts hk hT hl hlr hx hτ hI hplan hj
  have hTj := isGameTree_elongAt (l := l) hT hs0
  have hy := ylb hk hT hl hlr hx hI hτ hplan
  unfold Cj yOf
  rw [phase_rep hk hT hl hlr hx j hne]
  exact repair_real hk hTj (Xp T k l x j) (Xp_isInt hk hT hl hlr hx j hne)
    (fun ℓ hℓ => hy _ ⟨hs0, hsτ⟩ ℓ hℓ)
theorem excess_le {j : ℕ} (hj : j ≤ idx T k l x τ) :
    ((xOf T k l x j l : ℕ) : ℝ) - yOf T k l (eOf T k l x τ j) l ≤ 3 / 2 := by
  obtain ⟨hJ, -, htrJ⟩ := J_facts hk hT hl hlr hx hτ hI hplan
  unfold eOf yOf
  split_ifs with h
  · 
    have hne1 : T.elongPhase k l x (j + 1) ≠ none := by
      rw [phase_some_of_le hJ (show j + 1 ≤ idx T k l x τ by omega)]; simp
    have h1 := phase_some_of_le hne1 (le_refl (j + 1))
    obtain ⟨sj, xj, hjj, hc, hs', -⟩ := elongPhase_succ_some h1
    rw [phase_some_of_le hne1 (Nat.le_succ j)] at hjj
    simp only [Option.some.injEq, Prod.mk.injEq] at hjj
    obtain ⟨rfl, rfl⟩ := hjj
    have hjs := phase_some_of_le hne1 (Nat.le_succ j)
    obtain ⟨hs0, -, hst, -⟩ := phase_inv hk hT hl hlr hx j _ _ hjs
    obtain ⟨hlt, -, hbet⟩ := next_phase hk hT hl hlr hs0 hst hc
    rw [← hs'] at hlt hbet
    have hcont := ((elong_mono hk hT hl hlr).2.2 l (sOf T k l x (j + 1)) (hs0.trans hlt.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (sOf T k l x (j + 1))))
    have : ((xOf T k l x j l : ℕ) : ℝ) - 3 / 2 ≤ (T.elongAt l (sOf T k l x (j + 1))).fracMin k l := by
      apply ge_of_tendsto hcont
      filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
      have := (overloaded_empty_iff.1 (hbet u hu.1 hu.2)) l hl
      linarith
    linarith
  · have hjJ : j = idx T k l x τ := by omega
    subst hjJ
    have := stable_at hk hT hl hlr hx hτ
    rw [htrJ] at this
    linarith
theorem growth_j {j : ℕ} (hj : j ≤ idx T k l x τ) :
    potR (T.elongAt l (eOf T k l x τ j)) (yOf T k l (eOf T k l x τ j)) (xOf T k l x j) ≤
      potR (T.elongAt l (sOf T k l x j)) (yOf T k l (sOf T k l x j)) (xOf T k l x j) + Gj T k l x τ j := by
  obtain ⟨-, hs0, -⟩ := j_facts hk hT hl hlr hx hτ hI hplan hj
  obtain ⟨hse, -⟩ := e_facts hk hT hl hlr hx hτ hI hplan hj
  have hg := pot_growth hT hl hlr hs0 hse (yOf T k l (sOf T k l x j)) (yOf T k l (eOf T k l x τ j))
    (xOf T k l x j)
  have hex := excess_le hk hT hl hlr hx hτ hI hplan hj
  rw [mass_leaf hT _ hl, mass_leaf hT _ hl] at hg
  have hmax : max (((xOf T k l x j l : ℕ) : ℝ) - yOf T k l (eOf T k l x τ j) l - 1 / 2) 0 ≤ 1 :=
    max_le (by simp only [toReal_apply] at *; linarith) (by norm_num)
  try simp only [toReal_apply] at hg
  have h3 : (eOf T k l x τ j - sOf T k l x j) *
      max (((xOf T k l x j l : ℕ) : ℝ) - yOf T k l (eOf T k l x τ j) l - 1 / 2) 0 ≤
      eOf T k l x τ j - sOf T k l x j := by
    have := sub_nonneg.2 hse
    nlinarith
  unfold Gj
  linarith
theorem telescope : ∀ m, m ≤ idx T k l x τ →
    ∑ j ∈ Finset.range (m + 1), Cj T k l x j +
      potR (T.elongAt l (eOf T k l x τ m)) (yOf T k l (eOf T k l x τ m)) (xOf T k l x m) ≤
      potR (T.elongAt l (sOf T k l x 0)) (yOf T k l (sOf T k l x 0)) x +
        ∑ j ∈ Finset.range (m + 1), Gj T k l x τ j := by
  intro m
  induction m with
  | zero =>
    intro h0
    have h1 := repair_j hk hT hl hlr hx hτ hI hplan h0
    have h2 := growth_j hk hT hl hlr hx hτ hI hplan h0
    rw [zero_add, Finset.sum_range_one, Finset.sum_range_one]
    have : Xp T k l x 0 = x := by simp [Xp]
    rw [this] at h1
    linarith
  | succ m ih =>
    intro hm
    have h0 := ih (by omega)
    have h1 := repair_j hk hT hl hlr hx hτ hI hplan hm
    have h2 := growth_j hk hT hl hlr hx hτ hI hplan hm
    have he : eOf T k l x τ m = sOf T k l x (m + 1) := by unfold eOf; rw [if_pos (by omega)]
    have hX : Xp T k l x (m + 1) = xOf T k l x m := by simp [Xp]
    rw [he] at h0
    rw [hX] at h1
    have hC := Finset.sum_range_succ (Cj T k l x) (m + 1)
    have hG := Finset.sum_range_succ (Gj T k l x τ) (m + 1)
    linarith
theorem sum_e_sub : ∑ j ∈ Finset.range (idx T k l x τ + 1),
    (eOf T k l x τ j - sOf T k l x j) = τ := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range (idx T k l x τ), (eOf T k l x τ j - sOf T k l x j) =
      ∑ j ∈ Finset.range (idx T k l x τ), (sOf T k l x (j + 1) - sOf T k l x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    unfold eOf; rw [if_pos hj]
  rw [h1, Finset.sum_range_sub]
  have h0 : sOf T k l x 0 = 0 := (phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)).1
  have hJ : eOf T k l x τ (idx T k l x τ) = τ := by unfold eOf; rw [if_neg (lt_irrefl _)]
  rw [hJ, h0]; ring
theorem var_y_ge :
    ∑ j ∈ Finset.range (idx T k l x τ + 1), ENNReal.ofReal ((T.elongAt l (sOf T k l x j)).OT
      (yOf T k l (sOf T k l x j)) (yOf T k l (eOf T k l x τ j))) ≤
      T.variation l τ (fun s => (T.elongAt l s).fracMin k) := by
  set J := idx T k l x τ with hJdef
  set t : Fin (J + 2) → ℝ := fun i => if (i : ℕ) ≤ J then sOf T k l x i else τ with ht
  obtain ⟨hJne, hsJ, -⟩ := J_facts hk hT hl hlr hx hτ hI hplan
  have hmono : Monotone t := by
    intro i i' hii
    have hii' : (i : ℕ) ≤ i' := hii
    simp only [ht]
    split_ifs with h1 h2 h2
    · exact start_mono hk hT hl hlr hx (by rw [phase_some_of_le hJne h2]; simp) hii'
    · exact (j_facts hk hT hl hlr hx hτ hI hplan h1).2.2
    · omega
    · exact le_rfl
  have h0 : t 0 = 0 := by
    simp only [ht, Fin.val_zero, Nat.zero_le, if_true]
    exact (phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)).1
  have hlast : t (Fin.last (J + 1)) = τ := by
    simp only [ht, Fin.val_last]; rw [if_neg (by omega)]
  unfold WTree.variation
  refine le_trans ?_ (le_iSup_of_le (J + 1) (le_iSup_of_le t (le_iSup_of_le ⟨hmono, h0, hlast⟩ le_rfl)))
  rw [← Fin.sum_univ_eq_sum_range (fun j => ENNReal.ofReal ((T.elongAt l (sOf T k l x j)).OT
      (yOf T k l (sOf T k l x j)) (yOf T k l (eOf T k l x τ j))))]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) ≤ J := by omega
  have hc : t i.castSucc = sOf T k l x i := by simp only [ht, Fin.val_castSucc]; rw [if_pos hi]
  have hs : t i.succ = eOf T k l x τ i := by
    simp only [ht, Fin.val_succ, eOf]
    by_cases h : (i : ℕ) < J
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [hc, hs]; rfl
end Step3
end CollectiveTreeExploration.Async.P32H


open scoped BigOperators ENNReal
open Classical
open MeasureTheory
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
open CollectiveTreeExploration.Async.P32
open CollectiveTreeExploration.Async.P32H
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (l : ℕ) (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) (τ : ℝ) (hτ : 0 ≤ τ)
    (hplan : ∀ s ∈ Set.Ico 0 τ, 2 ≤ T.elongTrajectory k l x s l) :
    (∀ v : ℕ, Measurable (fun s : ℝ => T.elongTrajectory k l x s v)) ∧
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0))) +
        T.elongCost l τ (fun s => WTree.toReal (T.elongTrajectory k l x s)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, (T.elongAt l τ).len u *
          max (T.mass (WTree.toReal (T.elongTrajectory k l x τ)) u - T.mass ((T.elongAt l τ).fracMin k) u - 1 / 2) 0) ≤
      128 * T.elongCost l τ (fun s => (T.elongAt l s).fracMin k) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by
  refine ⟨fun v => traj_measurable hk hT hl hlr hx v, ?_⟩
  set J := idx T k l x τ with hJdef
  obtain ⟨-, -, htrJ⟩ := J_facts hk hT hl hlr hx hτ hI hplan
  have hs0 : sOf T k l x 0 = 0 := (phase_eq (elongPhase_zero (T := T) (k := k) (l := l) x)).1
  have hx0 : T.elongTrajectory k l x 0 = xOf T k l x 0 := by
    rw [(idx_spec hk hT hl hlr hx le_rfl).2, idx_zero hk hT hl hlr hx]
  have heJ : eOf T k l x τ J = τ := by unfold eOf; rw [if_neg (lt_irrefl _)]
  set PF := potR (T.elongAt l τ) (yOf T k l τ) (xOf T k l x J) with hPF
  set P0 := potR (T.elongAt l (sOf T k l x 0)) (yOf T k l (sOf T k l x 0)) x with hP0
  have hPFeq : 8 * ∑ u ∈ T.V.erase T.root, (T.elongAt l τ).len u *
      max (T.mass (WTree.toReal (T.elongTrajectory k l x τ)) u - T.mass ((T.elongAt l τ).fracMin k) u - 1 / 2) 0
      = PF := by rw [htrJ]; rfl
  have hP0eq : 8 * ∑ u ∈ T.V.erase T.root, T.len u *
      max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0 = P0 := by
    rw [hP0, hs0]; unfold yOf; rw [elongAt_zero]; rfl
  rw [hPFeq, hP0eq]
  have htel := telescope hk hT hl hlr hx hτ hI hplan J le_rfl
  rw [heJ] at htel
  set OTy : ℕ → ℝ := fun j => (T.elongAt l (sOf T k l x j)).OT (yOf T k l (sOf T k l x j))
    (yOf T k l (eOf T k l x τ j)) with hOTy
  have hG : ∑ j ∈ Finset.range (J + 1), Gj T k l x τ j =
      8 * ∑ j ∈ Finset.range (J + 1), OTy j + 8 * τ := by
    unfold Gj
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_e_sub hk hT hl hlr hx hτ hI hplan]
  rw [hG] at htel
  have hOTy0 : ∀ j ∈ Finset.range (J + 1), 0 ≤ OTy j := by
    intro j hj
    have := (j_facts hk hT hl hlr hx hτ hI hplan (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).2.1
    exact OT_nonneg (isGameTree_elongAt hT this) _ _
  have hSy0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), OTy j := Finset.sum_nonneg hOTy0
  have hPF0 : 0 ≤ PF := potR_nonneg (isGameTree_elongAt hT hτ) _ _
  have hP00 : 0 ≤ P0 := potR_nonneg (isGameTree_elongAt hT (le_of_eq hs0.symm)) _ _
  have hPsi0 : Psi T k l x 0 = T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0)) := by
    unfold Psi
    rw [idx_zero hk hT hl hlr hx, zero_add, Finset.sum_range_one, hx0]
    unfold Cj
    rw [hs0, elongAt_zero]
    simp [Xp]
  have hPsiτ : Psi T k l x τ = ∑ j ∈ Finset.range (J + 1), Cj T k l x j := rfl
  have hPsiMono := Psi_mono hk hT hl hlr hx (le_refl (0:ℝ)) hτ
  have hOT00 : 0 ≤ T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0)) := OT_nonneg hT _ _
  have hvar := var_traj_le hk hT hl hlr hx hτ
  set Iy := ∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal ((T.elongAt l s).fracMin k l) with hIy
  set Vy := T.variation l τ (fun s => (T.elongAt l s).fracMin k) with hVy
  have hylb := ylb hk hT hl hlr hx hI hτ hplan
  have hIx : ∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (WTree.toReal (T.elongTrajectory k l x s) l) ≤
      4 * Iy := by
    rw [hIy, ← lintegral_const_mul' _ _ (by norm_num)]
    apply setLIntegral_mono' measurableSet_Icc
    intro s hs
    have h1 := stable_at hk hT hl hlr hx hs.1
    have h2 := hylb s hs l hl
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simp only [toReal_apply]
    linarith
  have hτI : ENNReal.ofReal (8 * τ) ≤ 16 * Iy := by
    have h1 : ∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (1 / 2) ≤ Iy := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      exact ENNReal.ofReal_le_ofReal (hylb s hs l hl)
    rw [setLIntegral_const, Real.volume_Icc, sub_zero] at h1
    calc ENNReal.ofReal (8 * τ) = 16 * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal τ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ 16 * Iy := by gcongr
  have hVyge : ENNReal.ofReal (∑ j ∈ Finset.range (J + 1), OTy j) ≤ Vy := by
    rw [ENNReal.ofReal_sum_of_nonneg hOTy0]
    exact var_y_ge hk hT hl hlr hx hτ hI hplan
  have hfirst : ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0))) +
      T.variation l τ (fun s => WTree.toReal (T.elongTrajectory k l x s)) ≤
      ENNReal.ofReal (Psi T k l x τ) := by
    calc _ ≤ ENNReal.ofReal (Psi T k l x 0) + ENNReal.ofReal (Psi T k l x τ - Psi T k l x 0) := by
          have hvar' := hvar
          rw [hPsi0] at hvar' ⊢
          gcongr
      _ = ENNReal.ofReal (Psi T k l x τ) := by
          rw [← ENNReal.ofReal_add (by rw [hPsi0]; exact hOT00) (by linarith)]; congr 1; ring
  have hreal : Psi T k l x τ + PF ≤ P0 + 8 * ∑ j ∈ Finset.range (J + 1), OTy j + 8 * τ := by
    rw [hPsiτ]; linarith
  have hPsi_nn : 0 ≤ Psi T k l x τ := by rw [← hPsiτ] at *; linarith [hPsi0 ▸ hOT00]
  unfold WTree.elongCost
  calc ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0))) +
        ((∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (WTree.toReal (T.elongTrajectory k l x s) l)) +
          T.variation l τ (fun s => WTree.toReal (T.elongTrajectory k l x s))) + ENNReal.ofReal PF
      = (ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0))) +
          T.variation l τ (fun s => WTree.toReal (T.elongTrajectory k l x s))) + ENNReal.ofReal PF +
          ∫⁻ s in Set.Icc 0 τ, ENNReal.ofReal (WTree.toReal (T.elongTrajectory k l x s) l) := by ring
    _ ≤ ENNReal.ofReal (Psi T k l x τ) + ENNReal.ofReal PF + 4 * Iy := by gcongr
    _ = ENNReal.ofReal (Psi T k l x τ + PF) + 4 * Iy := by rw [ENNReal.ofReal_add hPsi_nn hPF0]
    _ ≤ ENNReal.ofReal (P0 + 8 * ∑ j ∈ Finset.range (J + 1), OTy j + 8 * τ) + 4 * Iy := by
        gcongr
    _ ≤ ENNReal.ofReal P0 + 8 * ENNReal.ofReal (∑ j ∈ Finset.range (J + 1), OTy j) +
          ENNReal.ofReal (8 * τ) + 4 * Iy := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hP00 (by positivity),
          ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal P0 + 8 * Vy + 16 * Iy + 4 * Iy := by gcongr
    _ ≤ 128 * (Iy + Vy) + ENNReal.ofReal P0 := by
        have h1 : (8 : ℝ≥0∞) * Vy ≤ 128 * Vy := by gcongr; norm_num
        have h2 : (16 : ℝ≥0∞) * Iy + 4 * Iy ≤ 128 * Iy := by
          rw [← add_mul]; gcongr; norm_num
        calc ENNReal.ofReal P0 + 8 * Vy + 16 * Iy + 4 * Iy
            = ENNReal.ofReal P0 + 8 * Vy + (16 * Iy + 4 * Iy) := by ring
          _ ≤ ENNReal.ofReal P0 + 128 * Vy + 128 * Iy := by gcongr
          _ = 128 * (Iy + Vy) + ENNReal.ofReal P0 := by ring
