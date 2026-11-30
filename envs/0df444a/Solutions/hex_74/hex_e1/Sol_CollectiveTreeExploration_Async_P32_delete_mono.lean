-- Prove2me | solution 1 for CollectiveTreeExploration.Async.P32.delete_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:29:05.40432+00:00
-- url     : https://prove2.me/submissions/aacdac2e-8238-49a3-b687-e10e4915481b

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Definitions.hex_c5.hex_07.Def_CollectiveTreeExploration_Async_WeightedTree
import Theorems.hex_1c.hex_6e.Thm_CollectiveTreeExploration_Async_lemma_3_1
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static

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
  refine ⟨?_, rfl, hleaves, Finset.erase_subset _ _, ?_⟩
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
  refine ⟨?_, rfl, hleaves, fun w hw => ((hmemV w).1 hw).1, hphi⟩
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
open Filter Topology
open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.MINLib
section DelMono
variable {T : WTree} {k : ℕ} {l : ℕ}
theorem eps_pos (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
theorem pexp_pos (hk : 2 ≤ k) : 0 < pexp k := by
  unfold pexp; linarith [eps_pos hk]
theorem fracMin_isMin (hk : 2 ≤ k) (hT : T.IsGameTree) : T.IsFracMinimizer k (T.fracMin k) :=
  (Aux.fracMin_static k hk T hT).1
theorem ext_frac {T' : WTree} (hleaves : T'.leaves = T.leaves.erase l) (hl : l ∈ T.leaves)
    {z : ℕ → ℝ} (hz : T'.IsFracConfig k z) : T.IsFracConfig k z := by
  have hzl : z l = 0 := hz.1 l (by rw [hleaves]; simp)
  refine ⟨fun v hv => hz.1 v (by rw [hleaves]; exact fun h => hv (Finset.mem_of_mem_erase h)),
    hz.2.1, ?_⟩
  rw [← Finset.add_sum_erase _ _ hl, hzl, zero_add, ← hleaves]; exact hz.2.2
theorem phi_setLen_le (hT : T.IsGameTree) {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {L : ℝ}
    (hL : T.len l ≤ L) (hk : 2 ≤ k) : T.Phi k y ≤ (T.setLen l L).Phi k y := by
  unfold WTree.Phi
  apply Finset.sum_le_sum
  intro u _
  show T.len u * T.mass y u ^ pexp k ≤ (T.setLen l L).len u * T.mass y u ^ pexp k
  have h0 : 0 ≤ T.mass y u ^ pexp k := Real.rpow_nonneg (mass_nonneg hy u) _
  by_cases hul : u = l
  · subst hul; rw [setLen_len_self]; exact mul_le_mul_of_nonneg_right hL h0
  · rw [setLen_len_ne _ _ _ hul]
theorem phi_setLen_eq (hT : T.IsGameTree) (hl : l ∈ T.leaves) {y : ℕ → ℝ} (hyl : y l = 0)
    (L : ℝ) (hk : 2 ≤ k) : (T.setLen l L).Phi k y = T.Phi k y := by
  unfold WTree.Phi
  apply Finset.sum_congr rfl
  intro u _
  show (T.setLen l L).len u * T.mass y u ^ pexp k = T.len u * T.mass y u ^ pexp k
  by_cases hul : u = l
  · subst hul
    rw [mass_leaf hT _ hl, hyl, Real.zero_rpow (pexp_pos hk).ne', mul_zero, mul_zero]
  · rw [setLen_len_ne _ _ _ hul]
theorem tendsto_mass {y : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ v, Tendsto (fun n => y n v) atTop (𝓝 (w v))) (u : ℕ) :
    Tendsto (fun n => T.mass (y n) u) atTop (𝓝 (T.mass w u)) := by
  unfold WTree.mass
  exact tendsto_finsetSum _ (fun v _ => h v)
theorem tendsto_phi (hk : 2 ≤ k) {y : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ v, Tendsto (fun n => y n v) atTop (𝓝 (w v))) :
    Tendsto (fun n => T.Phi k (y n)) atTop (𝓝 (T.Phi k w)) := by
  unfold WTree.Phi
  apply tendsto_finsetSum
  intro u _
  exact ((tendsto_mass h u).rpow_const (Or.inr (pexp_pos hk).le)).const_mul _
theorem delete_mono_proof (hk : 2 ≤ k) (hT : T.IsGameTree) (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) :
    ∀ ℓ ∈ (T.delete l).leaves, T.fracMin k ℓ ≤ (T.delete l).fracMin k ℓ := by
  have hD := delStruct hT hl hlr hsurv
  set T' := T.delete l with hT'def
  have hp := pexp_pos hk
  have hlV := leaves_subset hl
  have hl0 : 0 < T.len l := len_pos hT hlV hlr
  set Tn : ℕ → WTree := fun n => T.setLen l (T.len l + n) with hTn
  have hTng : ∀ n, (Tn n).IsGameTree := fun n => isGameTree_elongAt hT (Nat.cast_nonneg n)
  set Y : ℕ → ℕ → ℝ := fun n => (Tn n).fracMin k with hYdef
  have hYfrac : ∀ n, T.IsFracConfig k (Y n) := fun n => fracMin_isFrac hk (hTng n)
  have hY0 : Y 0 = T.fracMin k := by
    simp only [hYdef, hTn, Nat.cast_zero, add_zero, setLen_self]
  have hmem' : ∀ ℓ, ℓ ∈ T'.leaves ↔ ℓ ∈ T.leaves ∧ ℓ ≠ l := by
    intro ℓ; rw [hD.leaves, Finset.mem_erase]; tauto
  have hmono : ∀ ℓ ∈ T'.leaves, Monotone (fun n => Y n ℓ) := by
    intro ℓ hℓ
    rw [hmem'] at hℓ
    apply monotone_nat_of_le_succ
    intro n
    exact (elong_mono hk hT hl hlr).1 (n : ℝ) ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg n)
      (by push_cast; linarith) ℓ hℓ.1 hℓ.2
  have hbdd : ∀ v n, Y n v ≤ k := by
    intro v n
    by_cases hv : v ∈ T.leaves
    · rw [← (hYfrac n).2.2]
      exact Finset.single_le_sum (f := Y n) (fun w _ => (hYfrac n).2.1 w) hv
    · rw [(hYfrac n).1 v hv]; positivity
  set w : ℕ → ℝ := fun v => if v ∈ T'.leaves then ⨆ n, Y n v else 0 with hwdef
  have hbddA : ∀ v, BddAbove (Set.range (fun n => Y n v)) :=
    fun v => ⟨k, by rintro _ ⟨n, rfl⟩; exact hbdd v n⟩
  set z := T'.fracMin k with hzdef
  have hz' : T'.IsFracConfig k z := fracMin_isFrac hk hD.game
  have hzT : T.IsFracConfig k z := ext_frac hD.leaves hl hz'
  have hzl : z l = 0 := hz'.1 l (by rw [hmem']; simp)
  have hYl : Tendsto (fun n => Y n l) atTop (𝓝 0) := by
    set C := T.Phi k z with hC
    have hbound : ∀ n : ℕ, (T.len l + n) * (Y n l) ^ pexp k ≤ C := by
      intro n
      have h1 : (Tn n).Phi k (Y n) ≤ (Tn n).Phi k z := (fracMin_isMin hk (hTng n)).2 z hzT
      rw [phi_setLen_eq hT hl hzl _ hk] at h1
      refine le_trans ?_ h1
      unfold WTree.Phi
      have hlm : l ∈ (Tn n).V.erase (Tn n).root := Finset.mem_erase.2 ⟨hlr, hlV⟩
      have := Finset.single_le_sum (f := fun u => (Tn n).len u * (Tn n).mass (Y n) u ^ pexp k)
        (fun u hu => mul_nonneg (len_pos (hTng n) (Finset.mem_of_mem_erase hu)
          (Finset.ne_of_mem_erase hu)).le (Real.rpow_nonneg (mass_nonneg (hYfrac n).2.1 u) _)) hlm
      rw [mass_leaf (hTng n) _ hl, setLen_len_self] at this
      exact this
    have hupper : ∀ n : ℕ, Y n l ≤ (C / (T.len l + n)) ^ (pexp k)⁻¹ := by
      intro n
      have hpos : 0 < T.len l + n := by positivity
      have h1 : (Y n l) ^ pexp k ≤ C / (T.len l + n) := by
        rw [le_div_iff₀ hpos]; linarith [hbound n]
      have h0 : 0 ≤ Y n l := (hYfrac n).2.1 l
      calc Y n l = ((Y n l) ^ pexp k) ^ (pexp k)⁻¹ := (Real.rpow_rpow_inv h0 hp.ne').symm
        _ ≤ (C / (T.len l + n)) ^ (pexp k)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h1 (inv_pos.2 hp).le
    have h1 : Tendsto (fun n : ℕ => T.len l + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (C / (T.len l + n)) ^ (pexp k)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := C)).div_atTop h1
      have h3 := this.rpow_const (p := (pexp k)⁻¹) (Or.inr (inv_pos.2 hp).le)
      rwa [Real.zero_rpow (inv_pos.2 hp).ne'] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => (hYfrac n).2.1 l) hupper
  have hlim : ∀ v, Tendsto (fun n => Y n v) atTop (𝓝 (w v)) := by
    intro v
    by_cases hv : v ∈ T'.leaves
    · simp only [hwdef, if_pos hv]
      exact tendsto_atTop_ciSup (hmono v hv) (hbddA v)
    · simp only [hwdef, if_neg hv]
      by_cases hvl : v = l
      · rw [hvl]; exact hYl
      · have hvT : v ∉ T.leaves := fun h => hv ((hmem' v).2 ⟨h, hvl⟩)
        have : (fun n => Y n v) = fun _ => 0 := funext (fun n => (hYfrac n).1 v hvT)
        rw [this]; exact tendsto_const_nhds
  have hwge : ∀ v ∈ T'.leaves, Y 0 v ≤ w v := by
    intro v hv
    simp only [hwdef, if_pos hv]
    exact le_ciSup (hbddA v) 0
  have hwfrac : T'.IsFracConfig k w := by
    refine ⟨fun v hv => by simp only [hwdef, if_neg hv], ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ T'.leaves
      · exact le_trans ((hYfrac 0).2.1 v) (hwge v hv)
      · simp only [hwdef, if_neg hv]; rfl
    · have h1 : Tendsto (fun n => ∑ v ∈ T'.leaves, Y n v) atTop (𝓝 (∑ v ∈ T'.leaves, w v)) :=
        tendsto_finsetSum _ (fun v _ => hlim v)
      have h2 : ∀ n, ∑ v ∈ T'.leaves, Y n v = k - Y n l := by
        intro n
        rw [hD.leaves]
        have := (hYfrac n).2.2
        rw [← Finset.add_sum_erase _ _ hl] at this
        linarith
      simp only [h2] at h1
      have h3 : Tendsto (fun n => (k : ℝ) - Y n l) atTop (𝓝 (k - 0)) :=
        tendsto_const_nhds.sub hYl
      rw [sub_zero] at h3
      exact tendsto_nhds_unique h1 h3
  have hwmin : T'.IsFracMinimizer k w := by
    refine ⟨hwfrac, ?_⟩
    intro z' hz'
    have hz'T : T.IsFracConfig k z' := ext_frac hD.leaves hl hz'
    have hz'l : z' l = 0 := hz'.1 l (by rw [hmem']; simp)
    rw [hD.phi k w hp hwfrac.1, hD.phi k z' hp hz'.1]
    apply le_of_tendsto' (tendsto_phi hk hlim)
    intro n
    calc T.Phi k (Y n) ≤ (Tn n).Phi k (Y n) :=
          phi_setLen_le hT (hYfrac n).2.1 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hk
      _ ≤ (Tn n).Phi k z' := (fracMin_isMin hk (hTng n)).2 z' hz'T
      _ = T.Phi k z' := phi_setLen_eq hT hl hz'l _ hk
  have hweq : w = T'.fracMin k := (Aux.fracMin_static k hk T' hD.game).2.1 w hwmin
  have hwz : w = z := hweq.trans hzdef.symm
  intro ℓ hℓ
  rw [← hwz, ← hY0]
  exact hwge ℓ hℓ
end DelMono
end CollectiveTreeExploration.Async.P32


open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (l : ℕ)
    (hl : l ∈ T.leaves) (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) :
    ∀ ℓ ∈ (T.delete l).leaves, T.fracMin k ℓ ≤ (T.delete l).fracMin k ℓ :=
  P32.delete_mono_proof hk hT hl hlr hsurv
