-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.potential_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:43:18.395147+00:00
-- url     : https://prove2.me/submissions/0701251d-1164-4652-b7e3-05cbc73e28bb

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.TreeL
open CollectiveTreeExploration.Async.LB
lemma layer_nil : layer [] = {[]} := by simp [layer]
lemma layer_snoc (p : List Update) (u : Update) : layer (p ++ [u]) = applyUpdate (layer p) u := by
  simp [layer, List.foldl_append]
lemma mem_applyUpdate {L : Finset (List ℕ)} {u : Update} {v : List ℕ} :
    v ∈ applyUpdate L u ↔ (v ∈ L ∧ v ≠ u.1) ∨ ∃ i < u.2, v = u.1 ++ [i] := by
  simp only [applyUpdate, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨i, hi, rfl⟩
lemma mem_ancestors {S : Finset (List ℕ)} {v : List ℕ} : v ∈ ancestors S ↔ ∃ s ∈ S, v <+: s := by
  simp [ancestors, List.mem_inits]
lemma self_mem_ancestors {S : Finset (List ℕ)} {v : List ℕ} (hv : v ∈ S) : v ∈ ancestors S :=
  mem_ancestors.2 ⟨v, hv, List.prefix_refl v⟩
lemma ancestors_mono {S S' : Finset (List ℕ)} (h : S ⊆ S') : ancestors S ⊆ ancestors S' := by
  intro v hv; obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv; exact mem_ancestors.2 ⟨s, h hs, hvs⟩
lemma mem_treeNodes {h : List Update} {v : List ℕ} :
    v ∈ treeNodes h ↔ ∃ p, p <+: h ∧ v ∈ ancestors (layer p) := by
  unfold treeNodes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨h.take t, List.take_prefix t h, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨p.length, ?_, ?_⟩
    · simp only [Finset.mem_range]; have := hp.length_le; omega
    · rw [List.prefix_iff_eq_take.1 hp] at hv
      simpa [List.take_take] using hv
lemma treeNodes_snoc (p : List Update) (u : Update) :
    treeNodes (p ++ [u]) = treeNodes p ∪ ancestors (layer (p ++ [u])) := by
  ext v
  rw [Finset.mem_union, mem_treeNodes, mem_treeNodes]
  constructor
  · rintro ⟨q, hq, hv⟩
    rcases List.prefix_concat_iff.1 hq with rfl | hq'
    · exact Or.inr hv
    · exact Or.inl ⟨q, hq', hv⟩
  · rintro (⟨q, hq, hv⟩ | hv)
    · exact ⟨q, hq.trans (List.prefix_append _ _), hv⟩
    · exact ⟨p ++ [u], List.prefix_refl _, hv⟩
lemma treeNodes_mono {p h : List Update} (hp : p <+: h) : treeNodes p ⊆ treeNodes h := by
  intro v hv
  obtain ⟨q, hq, hv⟩ := mem_treeNodes.1 hv
  exact mem_treeNodes.2 ⟨q, hq.trans hp, hv⟩
lemma layer_sub_treeNodes (p : List Update) : layer p ⊆ treeNodes p := by
  intro v hv; exact mem_treeNodes.2 ⟨p, List.prefix_refl _, self_mem_ancestors hv⟩
lemma ancestors_sub_treeNodes (p : List Update) : ancestors (layer p) ⊆ treeNodes p := by
  intro v hv; exact mem_treeNodes.2 ⟨p, List.prefix_refl _, hv⟩
lemma treeNodes_nil : treeNodes [] = {[]} := by
  ext v; rw [mem_treeNodes]
  constructor
  · rintro ⟨q, hq, hv⟩
    rw [List.prefix_nil.1 hq, layer_nil] at hv
    obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
    rw [Finset.mem_singleton] at hs ⊢; subst hs; exact List.prefix_nil.1 hvs
  · intro hv; rw [Finset.mem_singleton] at hv; subst hv
    exact ⟨[], List.prefix_refl _, by rw [layer_nil]; exact self_mem_ancestors (by simp)⟩
lemma prefix_closed {h : List Update} {v w : List ℕ} (hv : v ∈ treeNodes h) (hw : w <+: v) :
    w ∈ treeNodes h := by
  obtain ⟨q, hq, hv⟩ := mem_treeNodes.1 hv
  obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
  exact mem_treeNodes.2 ⟨q, hq, mem_ancestors.2 ⟨s, hs, hw.trans hvs⟩⟩
lemma nil_mem_treeNodes (h : List Update) : [] ∈ treeNodes h :=
  treeNodes_mono (List.nil_prefix) (by rw [treeNodes_nil]; simp)
lemma wf_nil : WellFormed [] := by
  intro p u hpu; exact absurd (List.prefix_nil.1 hpu) (by simp)
lemma wf_snoc_iff {p : List Update} {u : Update} :
    WellFormed (p ++ [u]) ↔ WellFormed p ∧ u.1 ∈ layer p ∧ (layer (p ++ [u])).Nonempty := by
  constructor
  · intro hh
    refine ⟨fun q v hq => hh q v (hq.trans (List.prefix_append _ _)), hh p u (List.prefix_refl _)⟩
  · rintro ⟨hp, hu, hne⟩ q v hq
    rcases List.prefix_concat_iff.1 hq with heq | hq'
    · obtain ⟨h1, h2⟩ := List.append_inj' heq rfl
      subst h1; rw [List.singleton_inj] at h2; subst h2; exact ⟨hu, hne⟩
    · exact hp q v hq'
lemma wf_prefix {h p : List Update} (hh : WellFormed h) (hp : p <+: h) : WellFormed p :=
  fun q u hq => hh q u (hq.trans hp)
lemma width_prefix {w : ℕ} {h p : List Update} (hh : HasWidth w h) (hp : p <+: h) : HasWidth w p :=
  fun q hq => hh q (hq.trans hp)
lemma wf_induction {P : List Update → Prop} (h0 : P [])
    (hs : ∀ p u, WellFormed (p ++ [u]) → P p → P (p ++ [u])) :
    ∀ h, WellFormed h → P h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; exact h0
  | append_singleton p u ih =>
    intro hh; exact hs p u hh (ih (wf_snoc_iff.1 hh).1)
lemma treeNodes_snoc_sub {p : List Update} {u : Update} (hu : u.1 ∈ layer p) {v : List ℕ}
    (hv : v ∈ treeNodes (p ++ [u])) : v ∈ treeNodes p ∨ ∃ i < u.2, v = u.1 ++ [i] := by
  rw [treeNodes_snoc, Finset.mem_union] at hv
  rcases hv with hv | hv
  · exact Or.inl hv
  obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
  rw [layer_snoc, mem_applyUpdate] at hs
  rcases hs with ⟨hs, _⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl (ancestors_sub_treeNodes p (mem_ancestors.2 ⟨s, hs, hvs⟩))
  · rcases List.prefix_concat_iff.1 hvs with rfl | hvs'
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl (prefix_closed (layer_sub_treeNodes p hu) hvs')
lemma leaf_maximal : ∀ h, WellFormed h → ∀ ℓ ∈ layer h, ∀ v ∈ treeNodes h, ℓ <+: v → v = ℓ := by
  apply wf_induction
  · intro ℓ hℓ v hv hlv
    rw [layer_nil, Finset.mem_singleton] at hℓ
    rw [treeNodes_nil, Finset.mem_singleton] at hv
    rw [hv, hℓ]
  · intro p u hwf ih ℓ hℓ v hv hlv
    obtain ⟨_, hu, _⟩ := wf_snoc_iff.1 hwf
    rw [layer_snoc, mem_applyUpdate] at hℓ
    rcases treeNodes_snoc_sub hu hv with hv' | ⟨j, hj, rfl⟩
    · rcases hℓ with ⟨hℓ, _⟩ | ⟨i, hi, rfl⟩
      · exact ih ℓ hℓ v hv' hlv
      · have h1 := ih u.1 hu v hv' ((List.prefix_append _ _).trans hlv)
        have := hlv.length_le; rw [h1] at this; simp at this
    · rcases hℓ with ⟨hℓ, hne⟩ | ⟨i, hi, rfl⟩
      · rcases List.prefix_concat_iff.1 hlv with heq | hlv'
        · have h1 := ih u.1 hu ℓ (layer_sub_treeNodes p hℓ) (by rw [heq]; exact List.prefix_append _ _)
          rw [heq] at h1; simp at h1
        · exact absurd (ih ℓ hℓ u.1 (layer_sub_treeNodes p hu) hlv').symm hne
      · exact (hlv.eq_of_length (by simp)).symm
lemma fresh {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) (i : ℕ) :
    u.1 ++ [i] ∉ treeNodes p := by
  intro hmem
  obtain ⟨hp, hu, _⟩ := wf_snoc_iff.1 hwf
  have := leaf_maximal p hp u.1 hu _ hmem (List.prefix_append _ _)
  simp at this
lemma treeNodes_snoc_eq {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) :
    treeNodes (p ++ [u]) = treeNodes p ∪ (Finset.range u.2).image (fun i => u.1 ++ [i]) := by
  obtain ⟨_, hu, _⟩ := wf_snoc_iff.1 hwf
  ext v
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hv
    rcases treeNodes_snoc_sub hu hv with h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact treeNodes_mono (List.prefix_append _ _) h
    · apply layer_sub_treeNodes
      rw [layer_snoc, mem_applyUpdate]
      exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩
lemma numNodes_nil : numNodes [] = 1 := by simp [numNodes, treeNodes_nil]
lemma numNodes_snoc {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) :
    numNodes (p ++ [u]) = numNodes p + u.2 := by
  unfold numNodes
  rw [treeNodes_snoc_eq hwf, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_range]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv'
    exact fresh hwf i hv
lemma cost_snoc (x : FracAlg) (p : List Update) (u : Update) :
    cost x (p ++ [u]) = cost x p +
      transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
  unfold cost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · rw [List.take_append_of_le_length (le_refl _), List.take_length,
      show p.length + 1 = (p ++ [u]).length by simp, List.take_length]
lemma cost_nil (x : FracAlg) : cost x [] = 0 := by simp [cost]
lemma transport_nonneg (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) : 0 ≤ transport S μ ν := by
  unfold transport; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
lemma cost_nonneg (x : FracAlg) (h : List Update) : 0 ≤ cost x h := by
  unfold cost; exact Finset.sum_nonneg (fun _ _ => transport_nonneg _ _ _)
end CollectiveTreeExploration.Async.LB.TreeL


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
def Antichain (L : Finset (List ℕ)) : Prop := ∀ a ∈ L, ∀ b ∈ L, a <+: b → a = b
lemma antichain_layer {h : List Update} (hh : WellFormed h) : Antichain (layer h) :=
  fun a ha b hb hab => (leaf_maximal h hh a ha b (layer_sub_treeNodes h hb) hab).symm
lemma nodeMass_eq_filter (L : Finset (List ℕ)) (μ : List ℕ → ℝ) (u : List ℕ) :
    nodeMass L μ u = ∑ v ∈ L.filter (fun v => u <+: v), μ v := by
  unfold nodeMass; rw [Finset.sum_filter]
lemma nodeMass_leaf {L : Finset (List ℕ)} {μ : List ℕ → ℝ} {u : List ℕ} (hA : Antichain L)
    (hu : u ∈ L) : nodeMass L μ u = μ u := by
  rw [nodeMass_eq_filter]
  have : L.filter (fun v => u <+: v) = {u} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, huv⟩; exact (hA u hu v hv huv).symm
    · rintro rfl; exact ⟨hu, List.prefix_refl _⟩
  rw [this, Finset.sum_singleton]
lemma nodeMass_zero_of_not_mem {L : Finset (List ℕ)} {μ : List ℕ → ℝ} {u : List ℕ}
    (hu : u ∉ ancestors L) : nodeMass L μ u = 0 := by
  unfold nodeMass
  apply Finset.sum_eq_zero
  intro v hv
  rw [if_neg]
  intro huv; exact hu (mem_ancestors.2 ⟨v, hv, huv⟩)
lemma nodeMass_root {L : Finset (List ℕ)} {μ : List ℕ → ℝ} : nodeMass L μ [] = ∑ v ∈ L, μ v := by
  unfold nodeMass; simp
lemma nodeMass_nonneg' {L : Finset (List ℕ)} {μ : List ℕ → ℝ} (hμ : ∀ v, 0 ≤ μ v) (u : List ℕ) :
    0 ≤ nodeMass L μ u := by
  unfold nodeMass; exact Finset.sum_nonneg (fun v _ => by split_ifs <;> simp [hμ v])
lemma nodeMass_mono_sub {L : Finset (List ℕ)} {μ : List ℕ → ℝ} (hμ : ∀ v, 0 ≤ μ v) {u w : List ℕ}
    (huw : u <+: w) : nodeMass L μ w ≤ nodeMass L μ u := by
  unfold nodeMass
  apply Finset.sum_le_sum
  intro v _
  by_cases h : w <+: v
  · rw [if_pos h, if_pos (huw.trans h)]
  · rw [if_neg h]; split_ifs <;> simp [hμ v]
lemma nodeMass_add (L : Finset (List ℕ)) (μ ν : List ℕ → ℝ) (u : List ℕ) :
    nodeMass L (μ + ν) u = nodeMass L μ u + nodeMass L ν u := by
  unfold nodeMass; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
lemma nodeMass_smul (L : Finset (List ℕ)) (c : ℝ) (μ : List ℕ → ℝ) (u : List ℕ) :
    nodeMass L (c • μ) u = c * nodeMass L μ u := by
  unfold nodeMass; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
lemma nodeMass_sub (L : Finset (List ℕ)) (μ ν : List ℕ → ℝ) (u : List ℕ) :
    nodeMass L (μ - ν) u = nodeMass L μ u - nodeMass L ν u := by
  unfold nodeMass; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
lemma nodeMass_single {L : Finset (List ℕ)} {v : List ℕ} (hv : v ∈ L) (u : List ℕ) :
    nodeMass L (fun y => if y = v then 1 else 0) u = if u <+: v then 1 else 0 := by
  unfold nodeMass
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hv h
lemma nodeMass_superset {L S : Finset (List ℕ)} {μ : List ℕ → ℝ} (hLS : L ⊆ S)
    (hμ : ∀ v, v ∉ L → μ v = 0) (u : List ℕ) : nodeMass S μ u = nodeMass L μ u := by
  unfold nodeMass
  symm
  apply Finset.sum_subset hLS
  intro v _ hv; rw [hμ v hv]; simp
def kids (L : Finset (List ℕ)) (u : List ℕ) : Finset ℕ :=
  (L.filter (fun v => u <+: v ∧ u.length < v.length)).image (fun v => v.getD u.length 0)
lemma prefix_concat_iff_getD {u v : List ℕ} {i : ℕ} :
    u ++ [i] <+: v ↔ (u <+: v ∧ u.length < v.length ∧ v.getD u.length 0 = i) := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨[i] ++ r, by simp⟩, by simp, ?_⟩
    simp
  · rintro ⟨⟨r, rfl⟩, hlen, hget⟩
    cases r with
    | nil => simp at hlen
    | cons a r =>
      simp at hget
      subst hget
      exact ⟨r, by simp⟩
lemma mem_kids {L : Finset (List ℕ)} {u : List ℕ} {i : ℕ} :
    i ∈ kids L u ↔ u ++ [i] ∈ ancestors L := by
  unfold kids
  rw [Finset.mem_image, mem_ancestors]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.1, prefix_concat_iff_getD.2 ⟨hv.2.1, hv.2.2, rfl⟩⟩
  · rintro ⟨v, hv, hpre⟩
    obtain ⟨h1, h2, h3⟩ := prefix_concat_iff_getD.1 hpre
    exact ⟨v, Finset.mem_filter.2 ⟨hv, h1, h2⟩, h3⟩
lemma nodeMass_eq_sum_kids {L : Finset (List ℕ)} (μ : List ℕ → ℝ) {u : List ℕ} (hu : u ∉ L) :
    nodeMass L μ u = ∑ i ∈ kids L u, nodeMass L μ (u ++ [i]) := by
  rw [nodeMass_eq_filter]
  have hfil : L.filter (fun v => u <+: v) = L.filter (fun v => u <+: v ∧ u.length < v.length) := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, huv⟩
      refine ⟨hv, huv, ?_⟩
      rcases Nat.lt_or_ge u.length v.length with h | h
      · exact h
      · have := huv.eq_of_length (le_antisymm huv.length_le h); subst this; exact absurd hv hu
    · rintro ⟨hv, huv, _⟩; exact ⟨hv, huv⟩
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => v.getD u.length 0) (t := kids L u)
    (fun v hv => Finset.mem_image_of_mem _ hv)]
  apply Finset.sum_congr rfl
  intro i _
  rw [nodeMass_eq_filter]
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter, prefix_concat_iff_getD]
    tauto
  · intros; rfl
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
noncomputable def DeltaNode (L : Finset (List ℕ)) (u : List ℕ) : ℝ :=
  if u ∈ ancestors L then ∏ j ∈ Finset.range u.length, (1 / ((kids L (u.take j)).card : ℝ)) else 0
noncomputable def delta (L : Finset (List ℕ)) (v : List ℕ) : ℝ :=
  if v ∈ L then DeltaNode L v else 0
lemma getD_of_prefix {u v : List ℕ} (h : u <+: v) {k : ℕ} (hk : k < u.length) :
    v.getD k 0 = u.getD k 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hk]
lemma take_succ_eq {u : List ℕ} {j : ℕ} (hj : j < u.length) :
    u.take (j + 1) = u.take j ++ [u.getD j 0] := by
  rw [List.take_add_one, List.getD_eq_getElem _ _ hj]; simp [hj]
lemma kids_card_pos {L : Finset (List ℕ)} {u : List ℕ} (hu : u ∈ ancestors L) {j : ℕ}
    (hj : j < u.length) : 0 < (kids L (u.take j)).card := by
  apply Finset.card_pos.2
  refine ⟨u.getD j 0, mem_kids.2 ?_⟩
  rw [← take_succ_eq hj]
  obtain ⟨s, hs, hus⟩ := mem_ancestors.1 hu
  exact mem_ancestors.2 ⟨s, hs, (List.take_prefix _ _).trans hus⟩
lemma DeltaNode_nonneg (L : Finset (List ℕ)) (u : List ℕ) : 0 ≤ DeltaNode L u := by
  unfold DeltaNode; split_ifs
  · exact Finset.prod_nonneg (fun j _ => by positivity)
  · rfl
lemma delta_nonneg (L : Finset (List ℕ)) (v : List ℕ) : 0 ≤ delta L v := by
  unfold delta; split_ifs
  · exact DeltaNode_nonneg L v
  · rfl
lemma DeltaNode_child {L : Finset (List ℕ)} {u : List ℕ} {i : ℕ} (hui : u ++ [i] ∈ ancestors L) :
    DeltaNode L (u ++ [i]) = DeltaNode L u / (kids L u).card := by
  have hu : u ∈ ancestors L := by
    obtain ⟨s, hs, h⟩ := mem_ancestors.1 hui
    exact mem_ancestors.2 ⟨s, hs, (List.prefix_append _ _).trans h⟩
  unfold DeltaNode
  rw [if_pos hui, if_pos hu, List.length_append, List.length_singleton, Finset.prod_range_succ]
  rw [List.take_left' rfl, div_eq_mul_one_div]
  congr 1
  swap; · simp
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [List.take_append_of_le_length hj.le]
lemma nodeMass_delta {L : Finset (List ℕ)} (hA : Antichain L) :
    ∀ u, nodeMass L (delta L) u = DeltaNode L u := by
  set M := L.sup List.length
  have hlen : ∀ u ∈ ancestors L, u.length ≤ M := by
    intro u hu; obtain ⟨s, hs, h⟩ := mem_ancestors.1 hu
    exact h.length_le.trans (Finset.le_sup (f := List.length) hs)
  suffices H : ∀ n, ∀ u, M - u.length ≤ n → nodeMass L (delta L) u = DeltaNode L u from
    fun u => H _ u le_rfl
  intro n
  induction n with
  | zero =>
    intro u hn
    by_cases hu : u ∈ ancestors L
    · by_cases huL : u ∈ L
      · rw [nodeMass_leaf hA huL, delta, if_pos huL]
      · exfalso
        obtain ⟨s, hs, h⟩ := mem_ancestors.1 hu
        have h1 := hlen u hu
        have h2 : s.length ≤ M := Finset.le_sup (f := List.length) hs
        have : u = s := h.eq_of_length (le_antisymm h.length_le (by omega))
        exact huL (this ▸ hs)
    · rw [nodeMass_zero_of_not_mem hu, DeltaNode, if_neg hu]
  | succ n ih =>
    intro u hn
    by_cases hu : u ∈ ancestors L
    · by_cases huL : u ∈ L
      · rw [nodeMass_leaf hA huL, delta, if_pos huL]
      · rw [nodeMass_eq_sum_kids _ huL]
        have hpos : 0 < (kids L u).card := by
          obtain ⟨s, hs, h⟩ := mem_ancestors.1 hu
          have hlt : u.length < s.length := by
            rcases Nat.lt_or_ge u.length s.length with h' | h'
            · exact h'
            · have := h.eq_of_length (le_antisymm h.length_le h'); subst this; exact absurd hs huL
          have := kids_card_pos (L := L) (u := s) (self_mem_ancestors hs) hlt
          rwa [← List.prefix_iff_eq_take.1 h] at this
        rw [Finset.sum_congr rfl (fun i hi => by
          rw [ih (u ++ [i]) (by simp; omega), DeltaNode_child (mem_kids.1 hi)])]
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
    · rw [nodeMass_zero_of_not_mem hu, DeltaNode, if_neg hu]
lemma nil_mem_ancestors {L : Finset (List ℕ)} (hne : L.Nonempty) : [] ∈ ancestors L := by
  obtain ⟨v, hv⟩ := hne; exact mem_ancestors.2 ⟨v, hv, List.nil_prefix⟩
lemma delta_config {L : Finset (List ℕ)} (hA : Antichain L) (hne : L.Nonempty) :
    IsConfig L (delta L) := by
  refine ⟨delta_nonneg L, fun v hv => by simp [delta, hv], ?_⟩
  have := nodeMass_delta hA []
  rw [nodeMass_root] at this
  rw [this]; unfold DeltaNode; rw [if_pos (nil_mem_ancestors hne)]; simp
lemma ancestors_prefix {L : Finset (List ℕ)} {u w : List ℕ} (hu : u ∈ ancestors L) (hw : w <+: u) :
    w ∈ ancestors L := by
  obtain ⟨s, hs, h⟩ := mem_ancestors.1 hu; exact mem_ancestors.2 ⟨s, hs, hw.trans h⟩
lemma prod_kids_le {L : Finset (List ℕ)} {ℓ : List ℕ} (hℓ : ℓ ∈ L) :
    ∏ j ∈ Finset.range ℓ.length, (kids L (ℓ.take j)).card ≤ 2 ^ (L.card - 1) := by
  set c : ℕ → ℕ := fun j => (kids L (ℓ.take j)).card with hc
  have hmem : ∀ j < ℓ.length, ℓ.getD j 0 ∈ kids L (ℓ.take j) := by
    intro j hj
    rw [mem_kids, ← take_succ_eq hj]
    exact mem_ancestors.2 ⟨ℓ, hℓ, List.take_prefix _ _⟩
  have hc1 : ∀ j < ℓ.length, 1 ≤ c j := by
    intro j hj; exact Finset.card_pos.2 ⟨_, hmem j hj⟩
  set P := (Finset.range ℓ.length).sigma (fun j => (kids L (ℓ.take j)).erase (ℓ.getD j 0)) with hP
  have hcardP : P.card = ∑ j ∈ Finset.range ℓ.length, (c j - 1) := by
    rw [hP, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.card_erase_of_mem (hmem j (Finset.mem_range.1 hj))]
  let f : (Σ _ : ℕ, ℕ) → List ℕ := fun p =>
    if h : ∃ v ∈ L, ℓ.take p.1 ++ [p.2] <+: v then Classical.choose h else []
  have hf : ∀ p ∈ P, f p ∈ L ∧ ℓ.take p.1 ++ [p.2] <+: f p := by
    intro p hp
    rw [hP, Finset.mem_sigma, Finset.mem_erase] at hp
    have hex : ∃ v ∈ L, ℓ.take p.1 ++ [p.2] <+: v := mem_ancestors.1 (mem_kids.1 hp.2.2)
    simp only [f, dif_pos hex]
    exact Classical.choose_spec hex
  have hgetD : ∀ p ∈ P, (f p).getD p.1 0 = p.2 := by
    intro p hp
    have hp' := hp
    rw [hP, Finset.mem_sigma, Finset.mem_range] at hp'
    have := (prefix_concat_iff_getD.1 (hf p hp).2).2.2
    rwa [List.length_take, min_eq_left hp'.1.le] at this
  have hne : ∀ p ∈ P, p.2 ≠ ℓ.getD p.1 0 := by
    intro p hp
    rw [hP, Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1
  have hlt : ∀ p ∈ P, p.1 < ℓ.length := by
    intro p hp; rw [hP, Finset.mem_sigma, Finset.mem_range] at hp; exact hp.1
  have hpath : ∀ p ∈ P, ∀ j < p.1, (f p).getD j 0 = ℓ.getD j 0 := by
    intro p hp j hj
    have hl := hlt p hp
    have h1 : ℓ.take p.1 <+: f p := (List.prefix_append _ _).trans (hf p hp).2
    rw [getD_of_prefix h1 (by rw [List.length_take]; omega)]
    rw [getD_of_prefix (List.take_prefix p.1 ℓ) (by rw [List.length_take]; omega)]
  have hcard : P.card ≤ (L.erase ℓ).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      refine Finset.mem_erase.2 ⟨?_, (hf p hp).1⟩
      intro heq
      have := hgetD p hp
      rw [heq] at this
      exact hne p hp this.symm
    · intro p hp p' hp' hpp
      have hp1 := hgetD p hp; have hp2 := hgetD p' hp'
      rcases lt_trichotomy p.1 p'.1 with h | h | h
      · have := hpath p' hp' p.1 h
        rw [← hpp, hp1] at this
        exact absurd this (hne p hp)
      · obtain ⟨j, i⟩ := p; obtain ⟨j', i'⟩ := p'
        simp only at h; subst h
        simp only at hp1 hp2
        rw [hpp] at hp1; rw [hp1] at hp2; subst hp2; rfl
      · have := hpath p hp p'.1 h
        rw [hpp, hp2] at this
        exact absurd this (hne p' hp')
  rw [Finset.card_erase_of_mem hℓ] at hcard
  calc ∏ j ∈ Finset.range ℓ.length, c j ≤ ∏ j ∈ Finset.range ℓ.length, 2 ^ (c j - 1) := by
        apply Finset.prod_le_prod' 
        intro j hj
        have h1 := hc1 j (Finset.mem_range.1 hj)
        have := Nat.lt_two_pow_self (n := c j - 1)
        omega
    _ = 2 ^ (∑ j ∈ Finset.range ℓ.length, (c j - 1)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (L.card - 1) := Nat.pow_le_pow_right (by norm_num) (by rw [← hcardP]; exact hcard)
lemma DeltaNode_leaf_ge {L : Finset (List ℕ)} {ℓ : List ℕ} (hℓ : ℓ ∈ L) :
    1 / (2 : ℝ) ^ (L.card - 1) ≤ DeltaNode L ℓ := by
  unfold DeltaNode
  rw [if_pos (self_mem_ancestors hℓ)]
  have hpos : ∀ j ∈ Finset.range ℓ.length, (0 : ℝ) < (kids L (ℓ.take j)).card := by
    intro j hj
    exact_mod_cast kids_card_pos (self_mem_ancestors hℓ) (Finset.mem_range.1 hj)
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod]
  have h1 := prod_kids_le hℓ
  have h2 : (0 : ℝ) < ∏ j ∈ Finset.range ℓ.length, ((kids L (ℓ.take j)).card : ℝ) :=
    Finset.prod_pos hpos
  rw [← Nat.cast_prod] at h2
  apply one_div_le_one_div_of_le h2
  exact_mod_cast h1
lemma kids_mono {L L' : Finset (List ℕ)} (h : L' ⊆ L) (u : List ℕ) : kids L' u ⊆ kids L u := by
  intro i hi; rw [mem_kids] at hi ⊢; exact ancestors_mono h hi
lemma DeltaNode_le_of_sub {L L' : Finset (List ℕ)} (h : L' ⊆ L) {u : List ℕ}
    (hu : u ∈ ancestors L') : DeltaNode L u ≤ DeltaNode L' u := by
  unfold DeltaNode
  rw [if_pos hu, if_pos (ancestors_mono h hu)]
  apply Finset.prod_le_prod
  · intro j _; positivity
  · intro j hj
    have h1 : (0 : ℝ) < (kids L' (u.take j)).card := by
      exact_mod_cast kids_card_pos hu (Finset.mem_range.1 hj)
    apply one_div_le_one_div_of_le h1
    exact_mod_cast Finset.card_le_card (kids_mono h _)
section Fork
variable {L : Finset (List ℕ)} {ℓ : List ℕ} {c : ℕ}
lemma kid_not_mem_ancestors (hA : Antichain L) (hℓ : ℓ ∈ L) (i : ℕ) : ℓ ++ [i] ∉ ancestors L := by
  intro h
  obtain ⟨v, hv, hvi⟩ := mem_ancestors.1 h
  have := hA ℓ hℓ v hv ((List.prefix_append _ _).trans hvi)
  subst this
  have := hvi.length_le; simp at this
lemma ancestors_fork (hℓ : ℓ ∈ L) (hc : 1 ≤ c) :
    ancestors (applyUpdate L (ℓ, c)) = ancestors L ∪ (Finset.range c).image (fun i => ℓ ++ [i]) := by
  ext u
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hu
    obtain ⟨v, hv, huv⟩ := mem_ancestors.1 hu
    rw [mem_applyUpdate] at hv
    rcases hv with ⟨hv, _⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl (mem_ancestors.2 ⟨v, hv, huv⟩)
    · rcases List.prefix_concat_iff.1 huv with rfl | h
      · exact Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩
      · exact Or.inl (mem_ancestors.2 ⟨ℓ, hℓ, h⟩)
  · rintro (hu | ⟨i, hi, rfl⟩)
    · obtain ⟨v, hv, huv⟩ := mem_ancestors.1 hu
      by_cases hvl : v = ℓ
      · subst hvl
        refine mem_ancestors.2 ⟨v ++ [0], ?_, huv.trans (List.prefix_append _ _)⟩
        rw [mem_applyUpdate]; exact Or.inr ⟨0, hc, rfl⟩
      · exact mem_ancestors.2 ⟨v, by rw [mem_applyUpdate]; exact Or.inl ⟨hv, hvl⟩, huv⟩
    · exact self_mem_ancestors (by rw [mem_applyUpdate]; exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩)
lemma kids_fork_ne (hℓ : ℓ ∈ L) (hc : 1 ≤ c) {a : List ℕ} (ha : a ≠ ℓ) :
    kids (applyUpdate L (ℓ, c)) a = kids L a := by
  ext i
  rw [mem_kids, mem_kids, ancestors_fork hℓ hc, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, _, hj⟩)
    · exact h
    · have := List.append_inj_left' hj rfl; exact absurd this.symm ha
  · intro h; exact Or.inl h
lemma kids_fork_self (hA : Antichain L) (hℓ : ℓ ∈ L) (hc : 1 ≤ c) :
    kids (applyUpdate L (ℓ, c)) ℓ = Finset.range c := by
  ext i
  rw [mem_kids, ancestors_fork hℓ hc, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, hji⟩)
    · exact absurd h (kid_not_mem_ancestors hA hℓ i)
    · have := List.append_inj_right' hji rfl
      simp at this; rw [← this]; exact hj
  · intro h; exact Or.inr ⟨i, h, rfl⟩
lemma DeltaNode_fork_old (hA : Antichain L) (hℓ : ℓ ∈ L) (hc : 1 ≤ c) {u : List ℕ}
    (hu : u ∈ ancestors L) : DeltaNode (applyUpdate L (ℓ, c)) u = DeltaNode L u := by
  have hu' : u ∈ ancestors (applyUpdate L (ℓ, c)) := by
    rw [ancestors_fork hℓ hc]; exact Finset.mem_union_left _ hu
  unfold DeltaNode
  rw [if_pos hu, if_pos hu']
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [kids_fork_ne hℓ hc]
  intro heq
  obtain ⟨v, hv, huv⟩ := mem_ancestors.1 hu
  have h1 : ℓ <+: v := heq ▸ (List.take_prefix j u).trans huv
  have := hA ℓ hℓ v hv h1
  subst this
  have h2 := huv.length_le
  have h3 : (u.take j).length = j := by rw [List.length_take]; omega
  rw [heq] at h3
  omega
lemma DeltaNode_fork_kid (hA : Antichain L) (hℓ : ℓ ∈ L) (hc : 1 ≤ c) {i : ℕ} (hi : i < c) :
    DeltaNode (applyUpdate L (ℓ, c)) (ℓ ++ [i]) = DeltaNode L ℓ / c := by
  have hmem : ℓ ++ [i] ∈ ancestors (applyUpdate L (ℓ, c)) := by
    rw [ancestors_fork hℓ hc]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  rw [DeltaNode_child hmem, kids_fork_self hA hℓ hc, Finset.card_range,
    DeltaNode_fork_old hA hℓ hc (self_mem_ancestors hℓ)]
lemma sum_DeltaNode_fork (hA : Antichain L) (hℓ : ℓ ∈ L) (hc : 1 ≤ c) {U : Finset (List ℕ)}
    (hU : ancestors (applyUpdate L (ℓ, c)) ⊆ U) :
    ∑ u ∈ U, (DeltaNode (applyUpdate L (ℓ, c)) u - DeltaNode L u) = DeltaNode L ℓ := by
  set K := (Finset.range c).image (fun i => ℓ ++ [i])
  have hKU : K ⊆ U := by
    intro u hu; apply hU; rw [ancestors_fork hℓ hc]; exact Finset.mem_union_right _ hu
  rw [← Finset.sum_subset hKU]
  · rw [Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [DeltaNode_fork_kid hA hℓ hc (Finset.mem_range.1 hi), show DeltaNode L (ℓ ++ [i]) = 0 from by
        unfold DeltaNode; rw [if_neg (kid_not_mem_ancestors hA hℓ i)], sub_zero])]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    field_simp
  · intro u _ huK
    by_cases hu : u ∈ ancestors L
    · rw [DeltaNode_fork_old hA hℓ hc hu, sub_self]
    · have hu' : u ∉ ancestors (applyUpdate L (ℓ, c)) := by
        rw [ancestors_fork hℓ hc, Finset.mem_union]; tauto
      rw [DeltaNode, if_neg hu', DeltaNode, if_neg hu, sub_self]
end Fork
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
noncomputable def up (U : Finset (List ℕ)) (X Y : List ℕ → ℝ) : ℝ := ∑ u ∈ U, max (X u - Y u) 0
noncomputable def pot (U : Finset (List ℕ)) (D X Y : List ℕ → ℝ) : ℝ :=
  ∑ u ∈ U, max (Y u + D u - 2 * X u) 0
lemma up_nonneg (U : Finset (List ℕ)) (X Y : List ℕ → ℝ) : 0 ≤ up U X Y :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)
lemma pot_nonneg (U : Finset (List ℕ)) (D X Y : List ℕ → ℝ) : 0 ≤ pot U D X Y :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)
lemma up_triangle (U : Finset (List ℕ)) (X Y Z : List ℕ → ℝ) : up U X Z ≤ up U X Y + up U Y Z := by
  unfold up; rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro u _
  apply max_le
  · linarith [le_max_left (X u - Y u) 0, le_max_left (Y u - Z u) 0]
  · linarith [le_max_right (X u - Y u) 0, le_max_right (Y u - Z u) 0]
noncomputable def objF (L U : Finset (List ℕ)) (Zp D X : List ℕ → ℝ) (ζ : List ℕ → ℝ) : ℝ :=
  up U Zp (nodeMass L ζ) + pot U D X (nodeMass L ζ)
def TieOpt (L U : Finset (List ℕ)) (Zp D X : List ℕ → ℝ) (ζ : List ℕ → ℝ) : Prop :=
  IsConfig L ζ ∧ (∀ ζ', IsConfig L ζ' → objF L U Zp D X ζ ≤ objF L U Zp D X ζ') ∧
    (∀ ζ', IsConfig L ζ' → objF L U Zp D X ζ' = objF L U Zp D X ζ →
      up U Zp (nodeMass L ζ') ≤ up U Zp (nodeMass L ζ))
noncomputable def tieOpt (L U : Finset (List ℕ)) (Zp D X : List ℕ → ℝ) : List ℕ → ℝ :=
  open Classical in
  if h : ∃ ζ, TieOpt L U Zp D X ζ then Classical.choose h else 0
lemma tieOpt_spec {L U : Finset (List ℕ)} {Zp D X : List ℕ → ℝ} (h : ∃ ζ, TieOpt L U Zp D X ζ) :
    TieOpt L U Zp D X (tieOpt L U Zp D X) := by
  unfold tieOpt; rw [dif_pos h]; exact Classical.choose_spec h
lemma continuous_nodeMass (L : Finset (List ℕ)) (u : List ℕ) :
    Continuous (fun ζ : List ℕ → ℝ => nodeMass L ζ u) := by
  simp_rw [nodeMass_eq_filter]
  exact continuous_finsetSum _ (fun v _ => continuous_apply v)
lemma continuous_up (L U : Finset (List ℕ)) (Zp : List ℕ → ℝ) :
    Continuous (fun ζ : List ℕ → ℝ => up U Zp (nodeMass L ζ)) := by
  unfold up
  exact continuous_finsetSum _ (fun u _ =>
    ((continuous_const.sub (continuous_nodeMass L u)).max continuous_const))
lemma continuous_pot (L U : Finset (List ℕ)) (D X : List ℕ → ℝ) :
    Continuous (fun ζ : List ℕ → ℝ => pot U D X (nodeMass L ζ)) := by
  unfold pot
  exact continuous_finsetSum _ (fun u _ =>
    (((continuous_nodeMass L u).add continuous_const).sub continuous_const).max continuous_const)
lemma isCompact_configs (L : Finset (List ℕ)) : IsCompact {ζ : List ℕ → ℝ | IsConfig L ζ} := by
  apply (isCompact_univ_pi (fun _ : List ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · have : {ζ : List ℕ → ℝ | IsConfig L ζ} =
        (⋂ v, {ζ : List ℕ → ℝ | 0 ≤ ζ v}) ∩ (⋂ v, ⋂ (_ : v ∉ L), {ζ : List ℕ → ℝ | ζ v = 0}) ∩
          {ζ | ∑ v ∈ L, ζ v = 1} := by
      ext ζ; simp [IsConfig, and_assoc]
    rw [this]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter (fun v => isClosed_le continuous_const (continuous_apply v))
    · exact isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_eq (continuous_apply v) continuous_const))
    · exact isClosed_eq (continuous_finsetSum _ (fun v _ => continuous_apply v)) continuous_const
  · intro ζ hζ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro v
    refine ⟨hζ.1 v, ?_⟩
    by_cases hv : v ∈ L
    · rw [← hζ.2.2]
      exact Finset.single_le_sum (fun w _ => hζ.1 w) hv
    · rw [hζ.2.1 v hv]; norm_num
lemma exists_config {L : Finset (List ℕ)} (hne : L.Nonempty) : ∃ ζ, IsConfig L ζ := by
  obtain ⟨v, hv⟩ := hne
  refine ⟨fun y => if y = v then 1 else 0, fun y => by dsimp only; split_ifs <;> norm_num, fun y hy => ?_, ?_⟩
  · dsimp only; rw [if_neg]; rintro rfl; exact hy hv
  · rw [Finset.sum_ite_eq' L v (fun _ => (1 : ℝ)), if_pos hv]
lemma exists_tieOpt {L : Finset (List ℕ)} (hne : L.Nonempty) (U : Finset (List ℕ))
    (Zp D X : List ℕ → ℝ) : ∃ ζ, TieOpt L U Zp D X ζ := by
  set K := {ζ : List ℕ → ℝ | IsConfig L ζ}
  have hK := isCompact_configs L
  have hKne : K.Nonempty := exists_config hne
  have hF : Continuous (objF L U Zp D X) := (continuous_up L U Zp).add (continuous_pot L U D X)
  obtain ⟨ζ0, hζ0, hmin⟩ := hK.exists_isMinOn hKne hF.continuousOn
  set M := K ∩ (objF L U Zp D X) ⁻¹' {objF L U Zp D X ζ0}
  have hM : IsCompact M := hK.inter_right (isClosed_singleton.preimage hF)
  have hMne : M.Nonempty := ⟨ζ0, hζ0, rfl⟩
  obtain ⟨ζ, hζM, hmax⟩ := hM.exists_isMaxOn hMne (continuous_up L U Zp).continuousOn
  have hFζ : objF L U Zp D X ζ = objF L U Zp D X ζ0 := hζM.2
  refine ⟨ζ, hζM.1, fun ζ' hζ' => ?_, fun ζ' hζ' heq => ?_⟩
  · rw [hFζ]; exact hmin hζ'
  · exact hmax ⟨hζ', by rw [Set.mem_preimage, Set.mem_singleton_iff, heq, hFζ]⟩
lemma config_eq_of_up_zero {L U : Finset (List ℕ)} (hA : Antichain L) (hLU : L ⊆ U)
    {ζ ζ' : List ℕ → ℝ} (hζ : IsConfig L ζ) (hζ' : IsConfig L ζ')
    (h0 : up U (nodeMass L ζ) (nodeMass L ζ') = 0) : ζ = ζ' := by
  have hle : ∀ v ∈ L, ζ v ≤ ζ' v := by
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => le_max_right _ _)).1 h0 v (hLU hv)
    rw [nodeMass_leaf hA hv, nodeMass_leaf hA hv] at this
    have := le_max_left (ζ v - ζ' v) 0
    linarith
  have hsum : ∑ v ∈ L, ζ v = ∑ v ∈ L, ζ' v := by rw [hζ.2.2, hζ'.2.2]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  funext v
  by_cases hv : v ∈ L
  · exact heq v hv
  · rw [hζ.2.1 v hv, hζ'.2.1 v hv]
lemma tieOpt_strict {L U : Finset (List ℕ)} (hA : Antichain L) (hLU : L ⊆ U)
    {Zp D X ζ : List ℕ → ℝ} (hopt : TieOpt L U Zp D X ζ) {ζ' : List ℕ → ℝ} (hζ' : IsConfig L ζ')
    (hne : ζ' ≠ ζ) :
    pot U D X (nodeMass L ζ) < up U (nodeMass L ζ) (nodeMass L ζ') + pot U D X (nodeMass L ζ') := by
  by_contra hcon
  push Not at hcon
  have h1 := hopt.2.1 ζ' hζ'
  have htri := up_triangle U Zp (nodeMass L ζ) (nodeMass L ζ')
  unfold objF at h1
  have hup0 := up_nonneg U (nodeMass L ζ) (nodeMass L ζ')
  have heqF : objF L U Zp D X ζ' = objF L U Zp D X ζ := by unfold objF; linarith
  have h2 := hopt.2.2 ζ' hζ' heqF
  have hz : up U (nodeMass L ζ) (nodeMass L ζ') = 0 := by linarith
  exact hne (config_eq_of_up_zero hA hLU hopt.1 hζ' hz).symm
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
lemma prefix_of_both {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w) (hl : u.length ≤ v.length) :
    u <+: v := List.prefix_of_prefix_length_le hu hv hl
lemma tieOpt_five {L U : Finset (List ℕ)} (hA : Antichain L) (hU : ancestors L ⊆ U)
    {Zp δ x ζ : List ℕ → ℝ} (hδ : IsConfig L δ) (hx : IsConfig L x)
    (hopt : TieOpt L U Zp (nodeMass L δ) (nodeMass L x) ζ) :
    ∀ ℓ ∈ L, ζ ℓ ≤ max (2 * x ℓ - δ ℓ) 0 := by
  have hζ := hopt.1
  have hLU : L ⊆ U := fun v hv => hU (self_mem_ancestors hv)
  set g : List ℕ → ℝ := fun u => nodeMass L ζ u + nodeMass L δ u - 2 * nodeMass L x u with hgdef
  have hg_leaf : ∀ v ∈ L, g v = ζ v + δ v - 2 * x v := by
    intro v hv; simp only [hgdef, nodeMass_leaf hA hv]
  have hg_kids : ∀ u, u ∉ L → g u = ∑ i ∈ kids L u, g (u ++ [i]) := by
    intro u hu
    simp only [hgdef]
    rw [nodeMass_eq_sum_kids ζ hu, nodeMass_eq_sum_kids δ hu, nodeMass_eq_sum_kids x hu,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hg_root : g [] = 0 := by
    simp only [hgdef, nodeMass_root, hζ.2.2, hδ.2.2, hx.2.2]; ring
  set M := L.sup List.length
  have hlen : ∀ u ∈ ancestors L, u.length ≤ M := by
    intro u hu; obtain ⟨s, hs, h⟩ := mem_ancestors.1 hu
    exact h.length_le.trans (Finset.le_sup (f := List.length) hs)
  have descent : ∀ n, ∀ v ∈ ancestors L, M - v.length ≤ n → g v < 0 →
      ∃ ℓ' ∈ L, v <+: ℓ' ∧ ∀ u, v <+: u → u <+: ℓ' → g u < 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv hn hgv
      have hvL : v ∈ L := by
        obtain ⟨s, hs, h⟩ := mem_ancestors.1 hv
        have h2 : s.length ≤ M := Finset.le_sup (f := List.length) hs
        have h1 := hlen v hv
        have : v = s := h.eq_of_length (le_antisymm h.length_le (by omega))
        exact this ▸ hs
      refine ⟨v, hvL, List.prefix_refl _, fun u h1 h2 => ?_⟩
      have : u = v := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
      rwa [this]
    | succ n ih =>
      intro v hv hn hgv
      by_cases hvL : v ∈ L
      · refine ⟨v, hvL, List.prefix_refl _, fun u h1 h2 => ?_⟩
        have : u = v := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
        rwa [this]
      · rw [hg_kids v hvL] at hgv
        obtain ⟨i, hi, hgi⟩ : ∃ i ∈ kids L v, g (v ++ [i]) < 0 := by
          by_contra hcon
          push Not at hcon
          exact absurd (Finset.sum_nonneg hcon) (not_le.2 hgv)
        obtain ⟨ℓ', hℓ', hpre, hpath⟩ := ih (v ++ [i]) (mem_kids.1 hi) (by simp; omega) hgi
        refine ⟨ℓ', hℓ', (List.prefix_append _ _).trans hpre, fun u h1 h2 => ?_⟩
        rcases Nat.lt_or_ge v.length u.length with hl | hl
        · exact hpath u (prefix_of_both hpre h2 (by simp; omega)) h2
        · have : u = v := (h1.eq_of_length (le_antisymm h1.length_le hl)).symm
          rw [this]; rw [hg_kids v hvL]; exact hgv
  intro ℓ hℓ
  by_contra hcon
  push Not at hcon
  have hζℓ : 0 < ζ ℓ := lt_of_le_of_lt (le_max_right _ _) hcon
  have hgℓ : 0 < g ℓ := by
    rw [hg_leaf ℓ hℓ]; linarith [le_max_left (2 * x ℓ - δ ℓ) 0]
  set Pre := ℓ.inits.toFinset.filter (fun a => g a ≤ 0)
  have hPre : ([] : List ℕ) ∈ Pre := by
    simp only [Pre, Finset.mem_filter, List.mem_toFinset, List.mem_inits]
    exact ⟨List.nil_prefix, hg_root.le⟩
  obtain ⟨A, hAmem, hAmax⟩ := Pre.exists_max_image List.length ⟨[], hPre⟩
  simp only [Pre, Finset.mem_filter, List.mem_toFinset, List.mem_inits] at hAmem hAmax
  obtain ⟨hAℓ, hgA⟩ := hAmem
  have hpos : ∀ u, u <+: ℓ → A.length < u.length → 0 < g u := by
    intro u hu hl; by_contra h; push Not at h; have := hAmax u ⟨hu, h⟩; omega
  have hAlt : A.length < ℓ.length := by
    rcases Nat.lt_or_ge A.length ℓ.length with h | h
    · exact h
    · have : A = ℓ := hAℓ.eq_of_length (le_antisymm hAℓ.length_le h)
      rw [this] at hgA; linarith
  set i0 := ℓ.getD A.length 0
  have hc0 : A ++ [i0] <+: ℓ := prefix_concat_iff_getD.2 ⟨hAℓ, hAlt, rfl⟩
  have hgc0 : 0 < g (A ++ [i0]) := hpos _ hc0 (by simp)
  have hAL : A ∉ L := by
    intro hAL; have := hA A hAL ℓ hℓ hAℓ; subst this; omega
  have hi0 : i0 ∈ kids L A := mem_kids.2 (mem_ancestors.2 ⟨ℓ, hℓ, hc0⟩)
  have hsumA := hg_kids A hAL
  rw [← Finset.add_sum_erase _ _ hi0] at hsumA
  obtain ⟨i1, hi1, hgi1⟩ : ∃ i ∈ (kids L A).erase i0, g (A ++ [i]) < 0 := by
    by_contra hcon2; push Not at hcon2
    have := Finset.sum_nonneg hcon2; linarith
  have hi1ne : i1 ≠ i0 := (Finset.mem_erase.1 hi1).1
  have hi1A : A ++ [i1] ∈ ancestors L := mem_kids.1 (Finset.mem_erase.1 hi1).2
  obtain ⟨ℓ', hℓ', hpre', hneg⟩ := descent _ (A ++ [i1]) hi1A le_rfl hgi1
  have hℓ'getD : ℓ'.getD A.length 0 = i1 := (prefix_concat_iff_getD.1 hpre').2.2
  have hAℓ' : A <+: ℓ' := (List.prefix_append _ _).trans hpre'
  have hAlt' : A.length < ℓ'.length := (prefix_concat_iff_getD.1 hpre').2.1
  set P1 := ℓ.inits.toFinset.filter (fun u => A.length < u.length)
  set P2 := ℓ'.inits.toFinset.filter (fun u => A.length < u.length)
  have hmemP1 : ∀ u, u ∈ P1 ↔ u <+: ℓ ∧ A.length < u.length := by
    intro u; simp [P1, List.mem_inits]
  have hmemP2 : ∀ u, u ∈ P2 ↔ u <+: ℓ' ∧ A.length < u.length := by
    intro u; simp [P2, List.mem_inits]
  have hP1pos : ∀ u ∈ P1, 0 < g u := fun u hu => hpos u ((hmemP1 u).1 hu).1 ((hmemP1 u).1 hu).2
  have hP2neg : ∀ u ∈ P2, g u < 0 := by
    intro u hu
    obtain ⟨h1, h2⟩ := (hmemP2 u).1 hu
    exact hneg u (prefix_of_both hpre' h1 (by simp; omega)) h1
  have hcl1 : ∀ u, u <+: ℓ → ¬ u <+: ℓ' → u ∈ P1 := by
    intro u h1 h2
    refine (hmemP1 u).2 ⟨h1, ?_⟩
    by_contra hl; push Not at hl
    exact h2 ((prefix_of_both h1 hAℓ hl).trans hAℓ')
  have hcl2 : ∀ u, u <+: ℓ' → ¬ u <+: ℓ → u ∈ P2 := by
    intro u h1 h2
    refine (hmemP2 u).2 ⟨h1, ?_⟩
    by_contra hl; push Not at hl
    exact h2 ((prefix_of_both h1 hAℓ' hl).trans hAℓ)
  have hP1not : ∀ u ∈ P1, ¬ u <+: ℓ' := by
    intro u hu h
    obtain ⟨h1, h2⟩ := (hmemP1 u).1 hu
    have : A ++ [i0] <+: u := prefix_of_both hc0 h1 (by simp; omega)
    have h3 := (prefix_concat_iff_getD.1 (this.trans h)).2.2
    rw [hℓ'getD] at h3; exact hi1ne h3
  have hP2not : ∀ u ∈ P2, ¬ u <+: ℓ := by
    intro u hu h
    obtain ⟨h1, h2⟩ := (hmemP2 u).1 hu
    have : A ++ [i1] <+: u := prefix_of_both hpre' h1 (by simp; omega)
    have h3 := (prefix_concat_iff_getD.1 (this.trans h)).2.2
    exact hi1ne h3.symm
  have hℓP1 : ℓ ∈ P1 := (hmemP1 ℓ).2 ⟨List.prefix_refl _, hAlt⟩
  have hℓ'P2 : ℓ' ∈ P2 := (hmemP2 ℓ').2 ⟨List.prefix_refl _, hAlt'⟩
  have hℓℓ' : ℓ ≠ ℓ' := by
    intro h; exact hP1not ℓ hℓP1 (h ▸ List.prefix_refl _)
  set ε1 := P1.inf' ⟨ℓ, hℓP1⟩ g
  set ε2 := P2.inf' ⟨ℓ', hℓ'P2⟩ (fun u => - g u)
  set ε := min (ζ ℓ) (min ε1 ε2)
  have hε1 : 0 < ε1 := (Finset.lt_inf'_iff _).2 hP1pos
  have hε2 : 0 < ε2 := (Finset.lt_inf'_iff _).2 (fun u hu => by linarith [hP2neg u hu])
  have hε : 0 < ε := lt_min hζℓ (lt_min hε1 hε2)
  have hεζ : ε ≤ ζ ℓ := min_le_left _ _
  have hεP1 : ∀ u ∈ P1, ε ≤ g u := fun u hu =>
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ hu))
  have hεP2 : ∀ u ∈ P2, ε ≤ - g u := fun u hu =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le (fun u => - g u) hu))
  set e : List ℕ → List ℕ → ℝ := fun v y => if y = v then 1 else 0
  set ζ' : List ℕ → ℝ := ζ - ε • e ℓ + ε • e ℓ'
  have hζ'v : ∀ y, ζ' y = ζ y - ε * e ℓ y + ε * e ℓ' y := fun y => by simp [ζ']
  have hζ'cfg : IsConfig L ζ' := by
    refine ⟨fun y => ?_, fun y hy => ?_, ?_⟩
    · rw [hζ'v]; simp only [e]
      by_cases h1 : y = ℓ
      · subst h1; rw [if_pos rfl, if_neg hℓℓ']; linarith
      · rw [if_neg h1]; split_ifs <;> nlinarith [hζ.1 y]
    · rw [hζ'v, hζ.2.1 y hy]; simp only [e]
      rw [if_neg (show ¬ (y = ℓ) from fun h => hy (h ▸ hℓ)), if_neg (show ¬ (y = ℓ') from fun h => hy (h ▸ hℓ'))]; ring
    · simp only [hζ'v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e,
        Finset.sum_ite_eq' L, if_pos hℓ, if_pos hℓ', hζ.2.2]; ring
  have hζ'ne : ζ' ≠ ζ := by
    intro h; have := congrFun h ℓ; rw [hζ'v] at this; simp only [e, if_pos rfl, if_neg hℓℓ'] at this
    linarith
  have hNM : ∀ u, nodeMass L ζ' u = nodeMass L ζ u - ε * (if u <+: ℓ then 1 else 0) +
      ε * (if u <+: ℓ' then 1 else 0) := by
    intro u
    simp only [ζ', nodeMass_add, nodeMass_sub, nodeMass_smul, e, nodeMass_single hℓ, nodeMass_single hℓ']
  have hpt : ∀ u, max (nodeMass L ζ u - nodeMass L ζ' u) 0 = (if u ∈ P1 then ε else 0) ∧
      max (nodeMass L ζ' u + nodeMass L δ u - 2 * nodeMass L x u) 0 =
        max (g u) 0 - (if u ∈ P1 then ε else 0) := by
    intro u
    rw [hNM u]
    by_cases h1 : u ∈ P1
    · have ha : u <+: ℓ := ((hmemP1 u).1 h1).1
      have hb := hP1not u h1
      rw [if_pos ha, if_neg hb, if_pos h1]
      have := hεP1 u h1
      constructor
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by simp only [hgdef] at this ⊢; linarith), max_eq_left (by linarith)]
        simp only [hgdef]; ring
    · by_cases h2 : u ∈ P2
      · have hb : u <+: ℓ' := ((hmemP2 u).1 h2).1
        have ha := hP2not u h2
        rw [if_neg ha, if_pos hb, if_neg h1]
        have := hεP2 u h2
        have hg := hP2neg u h2
        constructor
        · rw [max_eq_right (by linarith)]
        · rw [max_eq_right (by simp only [hgdef] at this ⊢; linarith), max_eq_right hg.le]; ring
      · have hiff : (u <+: ℓ ↔ u <+: ℓ') := by
          constructor
          · intro ha; by_contra hb; exact h1 (hcl1 u ha hb)
          · intro hb; by_contra ha; exact h2 (hcl2 u hb ha)
        rw [if_neg h1]
        by_cases ha : u <+: ℓ
        · rw [if_pos ha, if_pos (hiff.1 ha)]
          constructor
          · simp
          · simp only [hgdef]; ring_nf
        · rw [if_neg ha, if_neg (fun hb => ha (hiff.2 hb))]
          constructor
          · simp
          · simp only [hgdef]; ring_nf
  have hstrict := tieOpt_strict hA hLU hopt hζ'cfg hζ'ne
  have hup : up U (nodeMass L ζ) (nodeMass L ζ') = ∑ u ∈ U, (if u ∈ P1 then ε else 0) := by
    unfold up; exact Finset.sum_congr rfl (fun u _ => (hpt u).1)
  have hpot' : pot U (nodeMass L δ) (nodeMass L x) (nodeMass L ζ') =
      pot U (nodeMass L δ) (nodeMass L x) (nodeMass L ζ) - ∑ u ∈ U, (if u ∈ P1 then ε else 0) := by
    unfold pot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun u _ => (hpt u).2)
  rw [hup, hpot'] at hstrict
  linarith
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
noncomputable def zstep (x : FracAlg) (p : List Update) (u : Update) (zp : List ℕ → ℝ) :
    List ℕ → ℝ :=
  tieOpt (layer (p ++ [u])) (treeNodes (p ++ [u])) (nodeMass (layer p) zp)
    (nodeMass (layer (p ++ [u])) (delta (layer (p ++ [u]))))
    (nodeMass (layer (p ++ [u])) (x (p ++ [u])))
noncomputable def rootMass : List ℕ → ℝ := fun v => if v = [] then 1 else 0
noncomputable def zPair (x : FracAlg) (h : List Update) : List Update × (List ℕ → ℝ) :=
  h.foldl (fun s u => (s.1 ++ [u], zstep x s.1 u s.2)) ([], rootMass)
lemma zPair_fst (x : FracAlg) (h : List Update) : (zPair x h).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton p u ih =>
    unfold zPair at ih ⊢; rw [List.foldl_append]; simp [ih]
noncomputable def zAlg (x : FracAlg) : FracAlg := fun h => (zPair x h).2
lemma zAlg_nil (x : FracAlg) : zAlg x [] = rootMass := rfl
lemma zAlg_snoc (x : FracAlg) (p : List Update) (u : Update) :
    zAlg x (p ++ [u]) = zstep x p u (zAlg x p) := by
  unfold zAlg
  have := zPair_fst x p
  unfold zPair at this ⊢
  rw [List.foldl_append]; simp [this]
lemma layer_nonempty_of_wf {h : List Update} (hh : WellFormed h) : (layer h).Nonempty := by
  induction h using List.reverseRecOn with
  | nil => rw [layer_nil]; simp
  | append_singleton p u _ => exact (wf_snoc_iff.1 hh).2.2
lemma rootMass_config : IsConfig (layer []) rootMass := by
  rw [layer_nil]
  refine ⟨fun v => by unfold rootMass; split_ifs <;> norm_num, fun v hv => ?_, ?_⟩
  · unfold rootMass; rw [if_neg]; simpa using hv
  · simp [rootMass]
lemma zAlg_tieOpt {x : FracAlg} {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) :
    TieOpt (layer (p ++ [u])) (treeNodes (p ++ [u])) (nodeMass (layer p) (zAlg x p))
      (nodeMass (layer (p ++ [u])) (delta (layer (p ++ [u]))))
      (nodeMass (layer (p ++ [u])) (x (p ++ [u]))) (zAlg x (p ++ [u])) := by
  rw [zAlg_snoc]
  exact tieOpt_spec (exists_tieOpt (layer_nonempty_of_wf hwf) _ _ _ _)
lemma zAlg_config (x : FracAlg) : ∀ h, WellFormed h → IsConfig (layer h) (zAlg x h) := by
  intro h hh
  induction h using List.reverseRecOn with
  | nil => exact rootMass_config
  | append_singleton p u _ => exact (zAlg_tieOpt hh).1
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
lemma sum_universe {U U' V : Finset (List ℕ)} (hU : V ⊆ U) (hU' : V ⊆ U') {f : List ℕ → ℝ}
    (hf : ∀ u, u ∉ V → f u = 0) : ∑ u ∈ U, f u = ∑ u ∈ U', f u := by
  rw [← Finset.sum_subset hU (fun u _ hu => hf u hu), Finset.sum_subset hU' (fun u _ hu => hf u hu)]
lemma up_self (U : Finset (List ℕ)) (X : List ℕ → ℝ) : up U X X = 0 := by simp [up]
lemma config_mono {L L' : Finset (List ℕ)} (h : L ⊆ L') {μ : List ℕ → ℝ} (hμ : IsConfig L μ) :
    IsConfig L' μ := by
  refine ⟨hμ.1, fun v hv => hμ.2.1 v (fun h' => hv (h h')), ?_⟩
  rw [← hμ.2.2]; symm
  exact Finset.sum_subset h (fun v _ hv => hμ.2.1 v hv)
lemma tieOpt_universe {L U U' V : Finset (List ℕ)} (hLV : ancestors L ⊆ V) (hU : V ⊆ U) (hU' : V ⊆ U')
    {Zp D X ζ : List ℕ → ℝ} (hZ : ∀ u, u ∉ V → Zp u = 0) (hD : ∀ u, u ∉ V → D u = 0)
    (hX : ∀ u, u ∉ V → X u = 0) (h : TieOpt L U Zp D X ζ) : TieOpt L U' Zp D X ζ := by
  have hNM : ∀ (μ : List ℕ → ℝ) u, u ∉ V → nodeMass L μ u = 0 :=
    fun μ u hu => nodeMass_zero_of_not_mem (fun h => hu (hLV h))
  have hup : ∀ μ, up U Zp (nodeMass L μ) = up U' Zp (nodeMass L μ) := by
    intro μ; unfold up
    exact sum_universe hU hU' (fun u hu => by rw [hZ u hu, hNM μ u hu]; simp)
  have hpot : ∀ μ, pot U D X (nodeMass L μ) = pot U' D X (nodeMass L μ) := by
    intro μ; unfold pot
    exact sum_universe hU hU' (fun u hu => by rw [hD u hu, hX u hu, hNM μ u hu]; simp)
  have hF : ∀ μ, objF L U Zp D X μ = objF L U' Zp D X μ := fun μ => by
    unfold objF; rw [hup, hpot]
  refine ⟨h.1, fun ζ' hζ' => ?_, fun ζ' hζ' heq => ?_⟩
  · rw [← hF, ← hF]; exact h.2.1 ζ' hζ'
  · rw [← hup, ← hup]; exact h.2.2 ζ' hζ' (by rw [hF, hF]; exact heq)
lemma max_diff_le {s t d : ℝ} (hd : 0 ≤ d) (h : s - t ≤ d) : max s 0 - max t 0 ≤ d := by
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs]; linarith [le_max_right t 0]
  · rw [max_eq_left hs]; linarith [le_max_left t 0]
lemma DeltaNode_zero_of_not_mem {L : Finset (List ℕ)} {u : List ℕ} (hu : u ∉ ancestors L) :
    DeltaNode L u = 0 := by unfold DeltaNode; rw [if_neg hu]
lemma DeltaNode_vanish {L : Finset (List ℕ)} {V : Finset (List ℕ)} (h : ancestors L ⊆ V) :
    ∀ u, u ∉ V → DeltaNode L u = 0 := fun u hu => DeltaNode_zero_of_not_mem (fun h' => hu (h h'))
lemma nodeMass_vanish {L : Finset (List ℕ)} {V : Finset (List ℕ)} (h : ancestors L ⊆ V)
    (μ : List ℕ → ℝ) : ∀ u, u ∉ V → nodeMass L μ u = 0 :=
  fun u hu => nodeMass_zero_of_not_mem (fun h' => hu (h h'))
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
lemma max_sub_le_of_nonneg {s t : ℝ} (hs : 0 ≤ s) : max s 0 - max t 0 ≤ s - t := by
  rw [max_eq_left hs]; linarith [le_max_left t 0]
lemma ancestors_layer_sub {p q : List Update} (hpq : p <+: q) : ancestors (layer p) ⊆ treeNodes q :=
  (ancestors_sub_treeNodes p).trans (treeNodes_mono hpq)
lemma zAlg_tieOpt_U {x : FracAlg} {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u]))
    {U : Finset (List ℕ)} (hU : treeNodes (p ++ [u]) ⊆ U) :
    TieOpt (layer (p ++ [u])) U (nodeMass (layer p) (zAlg x p))
      (nodeMass (layer (p ++ [u])) (delta (layer (p ++ [u]))))
      (nodeMass (layer (p ++ [u])) (x (p ++ [u]))) (zAlg x (p ++ [u])) := by
  have hV1 := ancestors_layer_sub (List.prefix_append p [u])
  have hV2 := ancestors_layer_sub (List.prefix_refl (p ++ [u]))
  exact tieOpt_universe hV2 (subset_refl _) hU (nodeMass_vanish hV1 _) (nodeMass_vanish hV2 _)
    (nodeMass_vanish hV2 _) (zAlg_tieOpt hwf)
theorem step_del {x : FracAlg} {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u]))
    (hc : u.2 = 0) (hxp : IsConfig (layer p) (x p))
    (hxq : IsConfig (layer (p ++ [u])) (x (p ++ [u])))
    {U : Finset (List ℕ)} (hU : treeNodes (p ++ [u]) ⊆ U) :
    up U (nodeMass (layer p) (zAlg x p)) (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
      + pot U (DeltaNode (layer (p ++ [u]))) (nodeMass (layer (p ++ [u])) (x (p ++ [u])))
          (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
      - pot U (DeltaNode (layer p)) (nodeMass (layer p) (x p)) (nodeMass (layer p) (zAlg x p))
    ≤ 2 * ∑ v ∈ U, |nodeMass (layer p) (x p) v - nodeMass (layer (p ++ [u])) (x (p ++ [u])) v|
      + ∑ v ∈ U, (DeltaNode (layer (p ++ [u])) v - DeltaNode (layer p) v) := by
  obtain ⟨hp, hu, hne⟩ := wf_snoc_iff.1 hwf
  set q := p ++ [u] with hq
  set Lp := layer p
  set Lq := layer q
  set ℓ := u.1
  have hLq : Lq = Lp.erase ℓ := by
    simp only [Lq, q, layer_snoc, applyUpdate, hc, Finset.range_zero, Finset.image_empty,
      Finset.union_empty]; rfl
  have hsub : Lq ⊆ Lp := by rw [hLq]; exact Finset.erase_subset _ _
  have hℓq : ℓ ∉ Lq := by rw [hLq]; exact Finset.notMem_erase _ _
  have hAp := antichain_layer hp
  have hAq := antichain_layer hwf
  have hzp := zAlg_config x p hp
  have hoptU := zAlg_tieOpt_U (x := x) hwf hU
  have hδq := delta_config hAq hne
  set δq := delta Lq
  set xq := x q
  set zp := zAlg x p
  set Zp := nodeMass Lp zp
  have hNMpq : ∀ μ : List ℕ → ℝ, (∀ v, v ∉ Lq → μ v = 0) → nodeMass Lp μ = nodeMass Lq μ :=
    fun μ hμ => funext (nodeMass_superset hsub hμ)
  have hLpne : Lp.Nonempty := ⟨ℓ, hu⟩
  have hUp : ancestors Lp ⊆ U := (ancestors_layer_sub (List.prefix_append p [u])).trans hU
  obtain ⟨zb, hzb⟩ := exists_tieOpt hLpne U Zp (nodeMass Lp δq) (nodeMass Lp xq)
  have hfive := tieOpt_five hAp hUp (config_mono hsub hδq) (config_mono hsub hxq) hzb ℓ hu
  rw [hδq.2.1 ℓ hℓq, hxq.2.1 ℓ hℓq] at hfive
  have hzbℓ : zb ℓ = 0 := le_antisymm (by simpa using hfive) (hzb.1.1 ℓ)
  have hzbq : IsConfig Lq zb := by
    refine ⟨hzb.1.1, fun v hv => ?_, ?_⟩
    · by_cases hvl : v = ℓ
      · rw [hvl, hzbℓ]
      · exact hzb.1.2.1 v (fun h => hv (by rw [hLq]; exact Finset.mem_erase.2 ⟨hvl, h⟩))
    · rw [hLq, Finset.sum_erase_eq_sub hu, hzbℓ, hzb.1.2.2]; ring
  have h1 := hoptU.2.1 zb hzbq
  have h2 := hzb.2.1 zp hzp
  have hrw : objF Lq U Zp (nodeMass Lq δq) (nodeMass Lq xq) zb =
      objF Lp U Zp (nodeMass Lp δq) (nodeMass Lp xq) zb := by
    unfold objF
    rw [hNMpq zb hzbq.2.1, hNMpq δq hδq.2.1, hNMpq xq hxq.2.1]
  have hkey : up U Zp (nodeMass Lq (zAlg x q)) + pot U (nodeMass Lq δq) (nodeMass Lq xq)
      (nodeMass Lq (zAlg x q)) ≤ pot U (nodeMass Lq δq) (nodeMass Lq xq) Zp := by
    have := h1.trans (hrw ▸ h2)
    unfold objF at this
    rw [up_self, zero_add, hNMpq δq hδq.2.1, hNMpq xq hxq.2.1] at this
    exact this
  have hΔq : nodeMass Lq δq = DeltaNode Lq := funext (nodeMass_delta hAq)
  rw [hΔq] at hkey
  have hAB : pot U (DeltaNode Lq) (nodeMass Lq xq) Zp - pot U (DeltaNode Lp) (nodeMass Lp (x p)) Zp ≤
      2 * ∑ v ∈ U, |nodeMass Lp (x p) v - nodeMass Lq xq v| + ∑ v ∈ U, (DeltaNode Lq v - DeltaNode Lp v) := by
    unfold pot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v ∈ ancestors Lq
    · apply max_diff_le
      · have := DeltaNode_le_of_sub hsub hv
        linarith [abs_nonneg (nodeMass Lp (x p) v - nodeMass Lq xq v)]
      · linarith [le_abs_self (nodeMass Lp (x p) v - nodeMass Lq xq v)]
    · rw [DeltaNode_zero_of_not_mem hv, nodeMass_zero_of_not_mem hv]
      have hZ : 0 ≤ Zp v := nodeMass_nonneg' hzp.1 v
      refine (max_sub_le_of_nonneg (by linarith)).trans ?_
      have := le_abs_self (nodeMass Lp (x p) v - 0)
      linarith
  linarith
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
theorem step_fork {x : FracAlg} {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u]))
    (hc : 1 ≤ u.2) (hxp : IsConfig (layer p) (x p))
    (hxq : IsConfig (layer (p ++ [u])) (x (p ++ [u])))
    {U : Finset (List ℕ)} (hU : treeNodes (p ++ [u]) ⊆ U) :
    up U (nodeMass (layer p) (zAlg x p)) (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
      + pot U (DeltaNode (layer (p ++ [u]))) (nodeMass (layer (p ++ [u])) (x (p ++ [u])))
          (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
      - pot U (DeltaNode (layer p)) (nodeMass (layer p) (x p)) (nodeMass (layer p) (zAlg x p))
    ≤ 2 * ∑ v ∈ U, |nodeMass (layer p) (x p) v - nodeMass (layer (p ++ [u])) (x (p ++ [u])) v|
      + zAlg x p u.1 + ∑ v ∈ U, (DeltaNode (layer (p ++ [u])) v - DeltaNode (layer p) v) := by
  obtain ⟨hp, hu, hne⟩ := wf_snoc_iff.1 hwf
  set q := p ++ [u] with hq
  set Lp := layer p
  set Lq := layer q
  set ℓ := u.1
  set c := u.2
  set K := (Finset.range c).image (fun i => ℓ ++ [i]) with hKdef
  set E := Lp.erase ℓ
  have hLq : Lq = E ∪ K := by simp only [Lq, q, layer_snoc, applyUpdate]; rfl
  have hLq' : Lq = applyUpdate Lp (ℓ, c) := by simp only [Lq, q, layer_snoc]; rfl
  have hAp := antichain_layer hp
  have hAq := antichain_layer hwf
  have hzp := zAlg_config x p hp
  have hoptU := zAlg_tieOpt_U (x := x) hwf hU
  have hδq := delta_config hAq hne
  set zp := zAlg x p
  set Zp := nodeMass Lp zp
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hKnot : ∀ v ∈ K, v ∉ ancestors Lp := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv; exact kid_not_mem_ancestors hAp hu i
  have hKnotLp : ∀ v ∈ K, v ∉ Lp := fun v hv h => hKnot v hv (self_mem_ancestors h)
  have hℓK : ℓ ∉ K := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h; have := congrArg List.length hi; simp at this
  have hdisj : Disjoint E K := by
    rw [Finset.disjoint_left]; intro v hv hvK; exact hKnotLp v hvK (Finset.mem_of_mem_erase hv)
  have hcardK : K.card = c := by
    rw [hKdef, Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_range]
  set z' : List ℕ → ℝ := fun v => if v ∈ K then zp ℓ / c else if v = ℓ then 0 else zp v with hz'def
  have hz'cfg : IsConfig Lq z' := by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · simp only [hz'def]; split_ifs
      · exact div_nonneg (hzp.1 ℓ) hcR.le
      · rfl
      · exact hzp.1 v
    · rw [hLq, Finset.mem_union, not_or] at hv
      simp only [hz'def, if_neg hv.2]
      split_ifs with h
      · rfl
      · exact hzp.2.1 v (fun h' => hv.1 (Finset.mem_erase.2 ⟨h, h'⟩))
    · rw [hLq, Finset.sum_union hdisj]
      have h1 : ∑ v ∈ E, z' v = ∑ v ∈ E, zp v := by
        apply Finset.sum_congr rfl; intro v hv
        simp only [hz'def, if_neg (fun h => hKnotLp v h (Finset.mem_of_mem_erase hv)),
          if_neg (Finset.ne_of_mem_erase hv)]
      have h2 : ∑ v ∈ K, z' v = zp ℓ := by
        rw [Finset.sum_congr rfl (fun v hv => (show z' v = zp ℓ / c by simp only [hz'def, if_pos hv])),
          Finset.sum_const, hcardK, nsmul_eq_mul]
        field_simp
      rw [h1, h2, Finset.sum_erase_eq_sub hu, hzp.2.2]; ring
  have hNMz' : ∀ v, nodeMass Lq z' v = Zp v + (if v ∈ K then zp ℓ / c else 0) := by
    intro v
    by_cases hvK : v ∈ K
    · have h1 : nodeMass Lq z' v = z' v :=
        nodeMass_leaf hAq (show v ∈ Lq by rw [hLq]; exact Finset.mem_union_right _ hvK)
      have h2 : Zp v = 0 := nodeMass_zero_of_not_mem (hKnot v hvK)
      rw [h1, h2, if_pos hvK]; simp only [hz'def, if_pos hvK]; ring
    · rw [if_neg hvK, add_zero]
      unfold nodeMass
      rw [hLq, Finset.sum_union hdisj]
      have h1 : ∑ v' ∈ E, (if v <+: v' then z' v' else 0) = ∑ v' ∈ E, (if v <+: v' then zp v' else 0) := by
        apply Finset.sum_congr rfl; intro v' hv'
        simp only [hz'def, if_neg (fun h => hKnotLp v' h (Finset.mem_of_mem_erase hv')),
          if_neg (Finset.ne_of_mem_erase hv')]
      have h2 : ∑ v' ∈ K, (if v <+: v' then z' v' else 0) = if v <+: ℓ then zp ℓ else 0 := by
        by_cases hvℓ : v <+: ℓ
        · rw [if_pos hvℓ]
          rw [Finset.sum_congr rfl (fun v' hv' => (show (if v <+: v' then z' v' else 0) = zp ℓ / c from by
            have hv'K := hv'
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv'
            rw [if_pos (hvℓ.trans (List.prefix_append _ _))]; simp only [hz'def, if_pos hv'K]))]
          rw [Finset.sum_const, hcardK, nsmul_eq_mul]
          field_simp
        · rw [if_neg hvℓ]
          apply Finset.sum_eq_zero; intro v' hv'
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv'
          rw [if_neg]
          intro h
          rcases List.prefix_concat_iff.1 h with h' | h'
          · exact hvK (h' ▸ hv')
          · exact hvℓ h'
      rw [h1, h2]
      show _ = nodeMass Lp zp v
      unfold nodeMass; rw [← Finset.sum_erase_add _ _ hu]
  have h12 := hoptU.2.1 z' hz'cfg
  unfold objF at h12
  have hup0 : up U Zp (nodeMass Lq z') = 0 := by
    unfold up
    apply Finset.sum_eq_zero; intro v _
    rw [hNMz' v]
    apply max_eq_right
    split_ifs
    · have := div_nonneg (hzp.1 ℓ) hcR.le; linarith
    · linarith
  rw [hup0, zero_add] at h12
  have hΔq : nodeMass Lq (delta Lq) = DeltaNode Lq := funext (nodeMass_delta hAq)
  rw [hΔq] at h12
  have h13 : pot U (DeltaNode Lq) (nodeMass Lq (x q)) (nodeMass Lq z') -
      pot U (DeltaNode Lq) (nodeMass Lp (x p)) (nodeMass Lq z') ≤
      2 * ∑ v ∈ U, |nodeMass Lp (x p) v - nodeMass Lq (x q) v| := by
    unfold pot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    apply max_diff_le (by positivity)
    linarith [le_abs_self (nodeMass Lp (x p) v - nodeMass Lq (x q) v)]
  have hKU : K ⊆ U := by
    intro v hv; apply hU; apply layer_sub_treeNodes; show v ∈ Lq; rw [hLq]; exact Finset.mem_union_right _ hv
  have h14 : pot U (DeltaNode Lq) (nodeMass Lp (x p)) (nodeMass Lq z') =
      pot U (DeltaNode Lp) (nodeMass Lp (x p)) Zp + (zp ℓ + DeltaNode Lp ℓ) := by
    unfold pot
    have hpt : ∀ v ∈ U, max (nodeMass Lq z' v + DeltaNode Lq v - 2 * nodeMass Lp (x p) v) 0 =
        max (Zp v + DeltaNode Lp v - 2 * nodeMass Lp (x p) v) 0 +
          (if v ∈ K then (zp ℓ + DeltaNode Lp ℓ) / c else 0) := by
      intro v _
      rw [hNMz' v]
      by_cases hvK : v ∈ K
      · have hvK' := hvK
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hvK
        have hk := DeltaNode_fork_kid hAp hu hc (Finset.mem_range.1 hi)
        rw [← hLq'] at hk
        have hZ0 : Zp (ℓ ++ [i]) = 0 := nodeMass_zero_of_not_mem (hKnot _ hvK')
        have hX0 : nodeMass Lp (x p) (ℓ ++ [i]) = 0 := nodeMass_zero_of_not_mem (hKnot _ hvK')
        have hD0 : DeltaNode Lp (ℓ ++ [i]) = 0 := DeltaNode_zero_of_not_mem (hKnot _ hvK')
        rw [if_pos hvK', if_pos hvK', hk, hZ0, hX0, hD0]
        have := div_nonneg (hzp.1 ℓ) hcR.le
        have h2 := div_nonneg (DeltaNode_nonneg Lp ℓ) hcR.le
        rw [max_eq_left (by linarith)]; norm_num; ring
      · rw [if_neg hvK, if_neg hvK, add_zero, add_zero]
        have hΔ : DeltaNode Lq v = DeltaNode Lp v := by
          by_cases hva : v ∈ ancestors Lp
          · rw [hLq', DeltaNode_fork_old hAp hu hc hva]
          · have : v ∉ ancestors Lq := by
              rw [hLq', ancestors_fork hu hc, Finset.mem_union]; tauto
            rw [DeltaNode_zero_of_not_mem this, DeltaNode_zero_of_not_mem hva]
        rw [hΔ]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, show U.filter (· ∈ K) = K from by
      ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hKU h, h⟩⟩]
    rw [Finset.sum_const, hcardK, nsmul_eq_mul]; field_simp
  have hΔsum : ∑ v ∈ U, (DeltaNode Lq v - DeltaNode Lp v) = DeltaNode Lp ℓ := by
    rw [hLq']; exact sum_DeltaNode_fork hAp hu hc (by rw [← hLq']; exact (ancestors_layer_sub (List.prefix_refl q)).trans hU)
  rw [hΔsum]
  linarith
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.TreeL
open CollectiveTreeExploration.Async.LB
lemma nodeMass_nonneg {S : Finset (List ℕ)} {μ : List ℕ → ℝ} (hμ : ∀ v, 0 ≤ μ v) (u : List ℕ) :
    0 ≤ nodeMass S μ u := by
  unfold nodeMass; exact Finset.sum_nonneg (fun v _ => by split_ifs <;> simp [hμ v])
lemma fork_transport_ge {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u]))
    {μ ν : List ℕ → ℝ} (hμ : IsConfig (layer p) μ) (hν : IsConfig (layer (p ++ [u])) ν) :
    μ u.1 ≤ transport (layer p ∪ layer (p ++ [u])) μ ν := by
  obtain ⟨hp, hu, _⟩ := wf_snoc_iff.1 hwf
  set ℓ := u.1
  set S := layer p ∪ layer (p ++ [u])
  set K := (Finset.range u.2).image (fun i => ℓ ++ [i]) with hK
  have hkidL : ∀ i < u.2, ℓ ++ [i] ∈ layer (p ++ [u]) := by
    intro i hi; rw [layer_snoc, mem_applyUpdate]; exact Or.inr ⟨i, hi, rfl⟩
  have hsub : insert ℓ K ⊆ ancestors S := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact self_mem_ancestors (Finset.mem_union_left _ hu)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact self_mem_ancestors (Finset.mem_union_right _ (hkidL i (Finset.mem_range.1 hi)))
  have hℓK : ℓ ∉ K := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
    have := congrArg List.length hi; simp at this
  have hμ0 : ∀ v, μ v ≠ 0 → v ∈ layer p := fun v hv => by
    by_contra h; exact hv (hμ.2.1 v h)
  have hν0 : ∀ v, ν v ≠ 0 → v ∈ layer (p ++ [u]) := fun v hv => by
    by_contra h; exact hv (hν.2.1 v h)
  have hMμℓ : μ ℓ ≤ nodeMass S μ ℓ := by
    unfold nodeMass
    calc μ ℓ = (if ℓ <+: ℓ then μ ℓ else 0) := by simp
      _ ≤ ∑ v ∈ S, (if ℓ <+: v then μ v else 0) :=
        Finset.single_le_sum (s := S) (f := fun v => if ℓ <+: v then μ v else 0)
          (fun v _ => by split_ifs <;> simp [hμ.1 v]) (Finset.mem_union_left _ hu)
  have hMμK : ∀ i, nodeMass S μ (ℓ ++ [i]) = 0 := by
    intro i
    unfold nodeMass
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with hv
    · by_contra hne
      have hvL := hμ0 v hne
      have := leaf_maximal p hp ℓ hu v (layer_sub_treeNodes p hvL)
        ((List.prefix_append _ _).trans hv)
      rw [this] at hv; have := hv.length_le; simp at this
    · rfl
  have hMνℓ : nodeMass S ν ℓ ≤ ∑ i ∈ Finset.range u.2, nodeMass S ν (ℓ ++ [i]) := by
    unfold nodeMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with hv
    · by_cases hne : ν v = 0
      · rw [hne]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hν.1 v])
      · have hvL := hν0 v hne
        rw [layer_snoc, mem_applyUpdate] at hvL
        rcases hvL with ⟨hvL, hvne⟩ | ⟨j, hj, rfl⟩
        · exact absurd (leaf_maximal p hp ℓ hu v (layer_sub_treeNodes p hvL) hv) hvne
        · show ν (ℓ ++ [j]) ≤ ∑ i ∈ Finset.range u.2, if ℓ ++ [i] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0
          calc ν (ℓ ++ [j]) = (if ℓ ++ [j] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0) := by simp
            _ ≤ _ := Finset.single_le_sum (f := fun i => if ℓ ++ [i] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0)
              (fun i _ => by split_ifs <;> simp [hν.1 _]) (Finset.mem_range.2 hj)
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hν.1 v])
  unfold transport
  calc μ ℓ ≤ (nodeMass S μ ℓ - nodeMass S ν ℓ) + ∑ i ∈ Finset.range u.2, nodeMass S ν (ℓ ++ [i]) := by
        linarith
    _ ≤ |nodeMass S μ ℓ - nodeMass S ν ℓ| + ∑ v ∈ K, |nodeMass S μ v - nodeMass S ν v| := by
        gcongr
        · exact le_abs_self _
        · rw [hK, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
          apply Finset.sum_le_sum; intro i _
          rw [hMμK i, zero_sub, abs_neg]; exact le_abs_self _
    _ = ∑ v ∈ insert ℓ K, |nodeMass S μ v - nodeMass S ν v| := by rw [Finset.sum_insert hℓK]
    _ ≤ ∑ v ∈ ancestors S, |nodeMass S μ v - nodeMass S ν v| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
theorem fork_count_aux (W : ℕ) (θ : ℝ) (x : FracAlg) (hx : FeasibleW W x) :
    ∀ h : List Update, WellFormed h → HasWidth W h →
    (∀ (p : List Update) (u : Update), p ++ [u] <+: h → 1 ≤ u.2 → θ < x p u.1) →
    θ * ((numNodes h : ℝ) - 1) ≤ (W : ℝ) * cost x h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _ _ _; simp [numNodes_nil, cost_nil]
  | append_singleton p u ih =>
    intro hwf hW hfork
    have hpp : p <+: p ++ [u] := List.prefix_append _ _
    have ihp := ih (wf_snoc_iff.1 hwf).1 (width_prefix hW hpp)
      (fun q v hq hc => hfork q v (hq.trans hpp) hc)
    rw [numNodes_snoc hwf, cost_snoc]
    have hstep : θ * (u.2 : ℝ) ≤ (W : ℝ) *
        transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
      have hT := transport_nonneg (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u]))
      rcases Nat.eq_zero_or_pos u.2 with h0 | hpos
      · rw [h0]; simp; positivity
      have hθ := hfork p u (List.prefix_refl _) hpos
      have hcfg1 := hx p (wf_snoc_iff.1 hwf).1 (width_prefix hW hpp)
      have hcfg2 := hx (p ++ [u]) hwf hW
      have hge := fork_transport_ge hwf hcfg1 hcfg2
      have hcW : u.2 ≤ W := by
        have : (Finset.range u.2).image (fun i => u.1 ++ [i]) ⊆ layer (p ++ [u]) := by
          intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
          rw [layer_snoc, mem_applyUpdate]; exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩
        have h1 := Finset.card_le_card this
        rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_range] at h1
        exact h1.trans (hW _ (List.prefix_refl _))
      have hcWR : (u.2 : ℝ) ≤ W := by exact_mod_cast hcW
      by_cases hθ0 : θ ≤ 0
      · have : θ * (u.2 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ0 (by positivity)
        have : 0 ≤ (W : ℝ) * transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by positivity
        linarith
      · push Not at hθ0
        calc θ * (u.2 : ℝ) ≤ θ * W := mul_le_mul_of_nonneg_left hcWR hθ0.le
          _ ≤ x p u.1 * W := mul_le_mul_of_nonneg_right hθ.le (by positivity)
          _ ≤ transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) * W :=
              mul_le_mul_of_nonneg_right hge (by positivity)
          _ = _ := by ring
    push_cast
    nlinarith
end CollectiveTreeExploration.Async.LB.TreeL


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
lemma transport_universe {L1 L2 U : Finset (List ℕ)} {μ ν : List ℕ → ℝ}
    (hμ : ∀ v, v ∉ L1 → μ v = 0) (hν : ∀ v, v ∉ L2 → ν v = 0) (hU : ancestors (L1 ∪ L2) ⊆ U) :
    transport (L1 ∪ L2) μ ν = ∑ u ∈ U, |nodeMass L1 μ u - nodeMass L2 ν u| := by
  unfold transport
  rw [Finset.sum_congr rfl (fun u _ => by
    rw [nodeMass_superset Finset.subset_union_left hμ, nodeMass_superset Finset.subset_union_right hν])]
  apply sum_universe (subset_refl _) hU
  intro u hu
  rw [nodeMass_zero_of_not_mem (fun h => hu (ancestors_mono Finset.subset_union_left h)),
    nodeMass_zero_of_not_mem (fun h => hu (ancestors_mono Finset.subset_union_right h))]
  simp
lemma abs_eq_two_max (a : ℝ) : |a| = 2 * max a 0 - a := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring
lemma sum_nodeMass_le {L U : Finset (List ℕ)} {μ : List ℕ → ℝ} (hμ : IsConfig L μ) {D : ℕ}
    (hD : ∀ v ∈ L, v.length ≤ D) : ∑ u ∈ U, nodeMass L μ u ≤ D + 1 := by
  unfold nodeMass
  rw [Finset.sum_comm]
  calc ∑ v ∈ L, ∑ u ∈ U, (if u <+: v then μ v else 0)
      = ∑ v ∈ L, μ v * ((U.filter (fun u => u <+: v)).card : ℝ) := by
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ L, μ v * ((D : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro v hv
        apply mul_le_mul_of_nonneg_left _ (hμ.1 v)
        have h1 : U.filter (fun u => u <+: v) ⊆ v.inits.toFinset := by
          intro u hu; rw [Finset.mem_filter] at hu; simpa [List.mem_inits] using hu.2
        have h2 := (Finset.card_le_card h1).trans (List.toFinset_card_le _)
        rw [List.length_inits] at h2
        have := hD v hv
        exact_mod_cast (show (U.filter (fun u => u <+: v)).card ≤ D + 1 by omega)
    _ = D + 1 := by rw [← Finset.sum_mul, hμ.2.2, one_mul]
lemma del_transport_ge {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) (hc : u.2 = 0)
    {μ ν : List ℕ → ℝ} (hμ : IsConfig (layer p) μ) (hν : IsConfig (layer (p ++ [u])) ν) :
    μ u.1 ≤ transport (layer p ∪ layer (p ++ [u])) μ ν := by
  obtain ⟨hp, hu, _⟩ := wf_snoc_iff.1 hwf
  have hA := antichain_layer hp
  have hLq : layer (p ++ [u]) = (layer p).erase u.1 := by
    simp only [layer_snoc, applyUpdate, hc, Finset.range_zero, Finset.image_empty, Finset.union_empty]
  unfold transport
  have hmem : u.1 ∈ ancestors (layer p ∪ layer (p ++ [u])) :=
    self_mem_ancestors (Finset.mem_union_left _ hu)
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => |nodeMass (layer p ∪ layer (p ++ [u])) μ v -
    nodeMass (layer p ∪ layer (p ++ [u])) ν v|) (fun _ _ => abs_nonneg _) hmem)
  rw [nodeMass_superset Finset.subset_union_left hμ.2.1, nodeMass_superset Finset.subset_union_right hν.2.1,
    nodeMass_leaf hA hu]
  have : nodeMass (layer (p ++ [u])) ν u.1 = 0 := by
    apply nodeMass_zero_of_not_mem
    intro h
    obtain ⟨v, hv, hlv⟩ := mem_ancestors.1 h
    rw [hLq] at hv
    have := hA u.1 hu v (Finset.mem_of_mem_erase hv) hlv
    exact Finset.ne_of_mem_erase hv this.symm
  rw [this, sub_zero]; exact le_abs_self _
lemma zAlg_le_two_x {w : ℕ} {x : FracAlg} (hx : FeasibleW w x) {p : List Update}
    (hp : WellFormed p) (hW : HasWidth w p) {ℓ : List ℕ} (hℓ : ℓ ∈ layer p) :
    zAlg x p ℓ ≤ 2 * x p ℓ := by
  have hxp := hx p hp hW
  induction p using List.reverseRecOn with
  | nil =>
    rw [layer_nil, Finset.mem_singleton] at hℓ; subst hℓ
    have h1 : x [] [] = 1 := by have := hxp.2.2; rwa [layer_nil, Finset.sum_singleton] at this
    rw [zAlg_nil, h1]; simp [rootMass]
  | append_singleton q u _ =>
    have hA := antichain_layer hp
    have hopt := zAlg_tieOpt (x := x) hp
    have h5 := tieOpt_five hA (ancestors_sub_treeNodes _) (delta_config hA (layer_nonempty_of_wf hp))
      hxp hopt ℓ hℓ
    have := delta_nonneg (layer (q ++ [u])) ℓ
    have := hxp.1 ℓ
    refine h5.trans (max_le (by linarith) (by linarith))
theorem zAlg_cost {w : ℕ} {x : FracAlg} (hx : FeasibleW w x) (h : List Update) (hh : WellFormed h)
    (hW : HasWidth w h) : cost (zAlg x) h ≤ 8 * cost x h + 3 * (depth h : ℝ) := by
  set U := treeNodes h
  let Φ : List Update → ℝ := fun p => pot U (DeltaNode (layer p)) (nodeMass (layer p) (x p))
    (nodeMass (layer p) (zAlg x p))
  let SΔ : List Update → ℝ := fun p => ∑ v ∈ U, DeltaNode (layer p) v
  let SZ : List Update → ℝ := fun p => ∑ v ∈ U, nodeMass (layer p) (zAlg x p) v
  have hroot : [] ∈ U := nil_mem_treeNodes h
  have claim : ∀ p, p <+: h → cost (zAlg x) p + 2 * Φ p - 2 * SΔ p - SZ p ≤ 8 * cost x p - 3 := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _
      have hΦ : Φ [] = 0 := by
        simp only [Φ, pot]
        apply Finset.sum_eq_zero; intro v _
        rw [layer_nil]
        by_cases hv : v = []
        · subst hv
          have hx0 : x [] [] = 1 := by
            have := (hx [] wf_nil (width_prefix hW List.nil_prefix)).2.2
            rwa [layer_nil, Finset.sum_singleton] at this
          simp [nodeMass, DeltaNode, zAlg_nil, rootMass, hx0, ancestors]; norm_num
        · have hv' : v ∉ ancestors ({[]} : Finset (List ℕ)) := by
            intro h'; obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 h'
            rw [Finset.mem_singleton] at hs; subst hs; exact hv (List.prefix_nil.1 hvs)
          rw [DeltaNode_zero_of_not_mem hv', nodeMass_zero_of_not_mem hv', nodeMass_zero_of_not_mem hv']
          simp
      have hS : ∀ f : List ℕ → ℝ, f [] = 1 → (∀ v, v ≠ [] → f v = 0) → ∑ v ∈ U, f v = 1 := by
        intro f h1 h0
        rw [Finset.sum_eq_single_of_mem [] hroot (fun v _ hv => h0 v hv), h1]
      have hΔ : SΔ [] = 1 := by
        apply hS
        · simp [DeltaNode, layer_nil, ancestors]
        · intro v hv
          apply DeltaNode_zero_of_not_mem
          rw [layer_nil]; intro h'; obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 h'
          rw [Finset.mem_singleton] at hs; subst hs; exact hv (List.prefix_nil.1 hvs)
      have hZ : SZ [] = 1 := by
        apply hS
        · simp [nodeMass, layer_nil, zAlg_nil, rootMass]
        · intro v hv
          apply nodeMass_zero_of_not_mem
          rw [layer_nil]; intro h'; obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 h'
          rw [Finset.mem_singleton] at hs; subst hs; exact hv (List.prefix_nil.1 hvs)
      rw [hΦ, hΔ, hZ, cost_nil, cost_nil]; norm_num
    | append_singleton p u ih =>
      intro hpu
      have hpp : p <+: p ++ [u] := List.prefix_append _ _
      have IH := ih (hpp.trans hpu)
      have hwf : WellFormed (p ++ [u]) := wf_prefix hh hpu
      have hp : WellFormed p := (wf_snoc_iff.1 hwf).1
      have hWq : HasWidth w (p ++ [u]) := width_prefix hW hpu
      have hWp : HasWidth w p := width_prefix hWq hpp
      have hxp := hx p hp hWp
      have hxq := hx (p ++ [u]) hwf hWq
      have hzp := zAlg_config x p hp
      have hzq := zAlg_config x (p ++ [u]) hwf
      have hUq : treeNodes (p ++ [u]) ⊆ U := treeNodes_mono hpu
      have hanc : ancestors (layer p ∪ layer (p ++ [u])) ⊆ U := by
        intro v hv
        obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
        rcases Finset.mem_union.1 hs with hs | hs
        · exact treeNodes_mono (hpp.trans hpu) (ancestors_sub_treeNodes p (mem_ancestors.2 ⟨s, hs, hvs⟩))
        · exact hUq (ancestors_sub_treeNodes _ (mem_ancestors.2 ⟨s, hs, hvs⟩))
      have h9 : up U (nodeMass (layer p) (zAlg x p)) (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
          + Φ (p ++ [u]) - Φ p ≤
          2 * ∑ v ∈ U, |nodeMass (layer p) (x p) v - nodeMass (layer (p ++ [u])) (x (p ++ [u])) v|
          + zAlg x p u.1 + (SΔ (p ++ [u]) - SΔ p) := by
        simp only [Φ, SΔ]
        rw [← Finset.sum_sub_distrib]
        rcases Nat.eq_zero_or_pos u.2 with hc | hc
        · have := step_del hwf hc hxp hxq hUq
          have := hzp.1 u.1
          linarith
        · exact step_fork hwf hc hxp hxq hUq
      have hxT := transport_universe (μ := x p) (ν := x (p ++ [u])) hxp.2.1 hxq.2.1 hanc
      have hzT := transport_universe (μ := zAlg x p) (ν := zAlg x (p ++ [u])) hzp.2.1 hzq.2.1 hanc
      have hxl : x p u.1 ≤ transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
        rcases Nat.eq_zero_or_pos u.2 with hc | hc
        · exact del_transport_ge hwf hc hxp hxq
        · exact fork_transport_ge hwf hxp hxq
      have hzl := zAlg_le_two_x hx hp hWp (wf_snoc_iff.1 hwf).2.1
      have hzsplit : transport (layer p ∪ layer (p ++ [u])) (zAlg x p) (zAlg x (p ++ [u])) =
          2 * up U (nodeMass (layer p) (zAlg x p)) (nodeMass (layer (p ++ [u])) (zAlg x (p ++ [u])))
          - (SZ p - SZ (p ++ [u])) := by
        rw [hzT]; simp only [SZ, up]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => abs_eq_two_max _)
      rw [cost_snoc, cost_snoc]
      rw [← hxT] at h9
      linarith
  have hfin := claim h (List.prefix_refl h)
  have hΦ0 : 0 ≤ Φ h := pot_nonneg _ _ _ _
  have hA := antichain_layer hh
  have hD : ∀ v ∈ layer h, v.length ≤ depth h := fun v hv =>
    Finset.le_sup (f := List.length) (layer_sub_treeNodes h hv)
  have hSΔ : SΔ h ≤ depth h + 1 := by
    simp only [SΔ]
    rw [Finset.sum_congr rfl (fun v _ => (nodeMass_delta hA v).symm)]
    exact sum_nodeMass_le (delta_config hA (layer_nonempty_of_wf hh)) hD
  have hSZ : SZ h ≤ depth h + 1 := sum_nodeMass_le (zAlg_config x h hh) hD
  linarith
end CollectiveTreeExploration.Async.LB.Pot


open scoped BigOperators
open CollectiveTreeExploration.Async
namespace CollectiveTreeExploration.Async.LB.Pot
open CollectiveTreeExploration.Async.LB TreeL
lemma zAlg_five {w : ℕ} (hw : 1 ≤ w) {x : FracAlg} (hx : FeasibleW w x) (h : List Update)
    (hh : WellFormed h) (hW : HasWidth w h) :
    ∀ ℓ ∈ layer h, 0 < zAlg x h ℓ → 1 / (2 : ℝ) ^ w < x h ℓ := by
  intro ℓ hℓ hz
  have hxh := hx h hh hW
  have h2w : (2 : ℝ) ≤ 2 ^ w := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  induction h using List.reverseRecOn with
  | nil =>
    rw [layer_nil, Finset.mem_singleton] at hℓ; subst hℓ
    have h1 : x [] [] = 1 := by have := hxh.2.2; rwa [layer_nil, Finset.sum_singleton] at this
    rw [h1, div_lt_one (by positivity)]; linarith
  | append_singleton q u _ =>
    have hA := antichain_layer hh
    have hopt := zAlg_tieOpt (x := x) hh
    have h5 := tieOpt_five hA (ancestors_sub_treeNodes _) (delta_config hA (layer_nonempty_of_wf hh))
      hxh hopt ℓ hℓ
    have hpos : 0 < 2 * x (q ++ [u]) ℓ - delta (layer (q ++ [u])) ℓ := by
      by_contra hc; push Not at hc
      rw [max_eq_right hc] at h5; linarith
    have hδ : 1 / (2 : ℝ) ^ ((layer (q ++ [u])).card - 1) ≤ delta (layer (q ++ [u])) ℓ := by
      unfold delta; rw [if_pos hℓ]; exact DeltaNode_leaf_ge hℓ
    have hcard : (layer (q ++ [u])).card ≤ w := hW _ (List.prefix_refl _)
    have hle : 1 / (2 : ℝ) ^ (w - 1) ≤ 1 / (2 : ℝ) ^ ((layer (q ++ [u])).card - 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hw' : (2 : ℝ) ^ w = 2 * 2 ^ (w - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 / (2 : ℝ) ^ w = (1 / (2 : ℝ) ^ (w - 1)) / 2 := by rw [hw']; field_simp
    rw [this]; linarith
end CollectiveTreeExploration.Async.LB.Pot
theorem solution (w : ℕ) (hw : 1 ≤ w) (x : LB.FracAlg) (hx : LB.FeasibleW w x) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧
      ∀ h : List LB.Update, LB.WellFormed h → LB.HasWidth w h →
        LB.cost z h ≤ 8 * LB.cost x h + 3 * (LB.depth h : ℝ) ∧
        ∀ ℓ ∈ LB.layer h, 0 < z h ℓ → 1 / (2 : ℝ) ^ w < x h ℓ :=
  ⟨LB.Pot.zAlg x, fun h hh _ => LB.Pot.zAlg_config x h hh,
    fun h hh hW => ⟨LB.Pot.zAlg_cost hx h hh hW, LB.Pot.zAlg_five hw hx h hh hW⟩⟩
