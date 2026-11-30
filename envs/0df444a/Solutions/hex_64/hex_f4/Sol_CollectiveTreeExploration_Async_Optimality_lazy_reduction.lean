-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.lazy_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:15.885726+00:00
-- url     : https://prove2.me/submissions/33cf2efc-23ed-4d45-aed7-57ec18761fce

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.LB.LazyAux
open CollectiveTreeExploration.Async.LB
open Classical
lemma layer_concat (p : List Update) (u : Update) :
    layer (p ++ [u]) = applyUpdate (layer p) u := by
  simp [layer, List.foldl_append]
lemma mem_applyUpdate {L : Finset (List ℕ)} {u : Update} {v : List ℕ} :
    v ∈ applyUpdate L u ↔ (v ≠ u.1 ∧ v ∈ L) ∨ ∃ i < u.2, u.1 ++ [i] = v := by
  unfold applyUpdate
  simp [Finset.mem_erase]
lemma wf_nil : WellFormed [] := by
  intro p u h
  have := h.length_le
  simp at this
lemma wf_concat {p : List Update} {u : Update} :
    WellFormed (p ++ [u]) ↔ WellFormed p ∧ u.1 ∈ layer p ∧ (layer (p ++ [u])).Nonempty := by
  constructor
  · intro h
    exact ⟨fun q v hq => h q v (hq.trans (List.prefix_append _ _)), h p u (List.prefix_refl _)⟩
  · rintro ⟨h1, h2, h3⟩ q v hq
    rcases List.prefix_concat_iff.mp hq with h | h
    · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      have := List.singleton_inj.mp h'
      subst this
      exact ⟨h2, h3⟩
    · exact h1 q v h
lemma wf_prefix {p q : List Update} (h : WellFormed q) (hp : p <+: q) : WellFormed p :=
  fun r u hr => h r u (hr.trans hp)
lemma width_nil (W : ℕ) (hW : 1 ≤ W) : HasWidth W [] := by
  intro p hp
  rw [List.prefix_nil.mp hp]
  simpa [layer] using hW
lemma width_concat {W : ℕ} {p : List Update} {u : Update} :
    HasWidth W (p ++ [u]) ↔ HasWidth W p ∧ (layer (p ++ [u])).card ≤ W := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (hq.trans (List.prefix_append _ _)), h _ (List.prefix_refl _)⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases List.prefix_concat_iff.mp hq with h | h
    · rw [h]; exact h2
    · exact h1 q h
lemma width_prefix {W : ℕ} {p q : List Update} (h : HasWidth W q) (hp : p <+: q) : HasWidth W p :=
  fun r hr => h r (hr.trans hp)
def Anti (L : Finset (List ℕ)) : Prop := ∀ a ∈ L, ∀ b ∈ L, a <+: b → a = b
lemma prefix_comparable {a b c : List ℕ} (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix ha hb
lemma anti_layer : ∀ q : List Update, WellFormed q → Anti (layer q) := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro _ a ha b hb _
    simp [layer] at ha hb; rw [ha, hb]
  | append_singleton p u ih =>
    intro hwf
    obtain ⟨hp, hu, -⟩ := wf_concat.mp hwf
    have A := ih hp
    rw [layer_concat]
    intro a ha b hb hab
    rw [mem_applyUpdate] at ha hb
    rcases ha with ⟨ha1, ha2⟩ | ⟨i, hi, rfl⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨j, hj, rfl⟩
    · exact A a ha2 b hb2 hab
    · 
      exfalso
      rcases List.prefix_concat_iff.mp hab with h | h
      · 
        have := A u.1 hu a ha2 (by rw [h]; exact List.prefix_append _ _)
        exact ha1 this.symm
      · exact ha1 (A a ha2 u.1 hu h)
    · exfalso
      have : u.1 <+: b := (List.prefix_append _ _).trans hab
      exact hb1 (A u.1 hu b hb2 this).symm
    · have hl := hab.length_le
      have := hab.eq_of_length (by simp)
      exact this
lemma mem_ancestors {S : Finset (List ℕ)} {v : List ℕ} : v ∈ ancestors S ↔ ∃ x ∈ S, v <+: x := by
  unfold ancestors
  simp [List.mem_inits]
lemma take_concat_le (p : List Update) (u : Update) (t : ℕ) (ht : t ≤ p.length) :
    (p ++ [u]).take t = p.take t := List.take_append_of_le_length ht
lemma treeNodes_concat (p : List Update) (u : Update) :
    treeNodes (p ++ [u]) = treeNodes p ∪ ancestors (layer (p ++ [u])) := by
  unfold treeNodes
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.biUnion_insert]
  rw [List.take_of_length_le (by simp), Finset.union_comm]
  congr 1
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  rw [take_concat_le p u t (by omega)]
lemma treeNodes_nil : treeNodes [] = {[]} := by
  unfold treeNodes ancestors; simp [layer]
lemma mem_treeNodes {p : List Update} {v : List ℕ} :
    v ∈ treeNodes p ↔ ∃ t ≤ p.length, ∃ x ∈ layer (p.take t), v <+: x := by
  unfold treeNodes
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_ancestors]
  constructor
  · rintro ⟨t, ht, x, hx, hv⟩; exact ⟨t, by omega, x, hx, hv⟩
  · rintro ⟨t, ht, x, hx, hv⟩; exact ⟨t, by omega, x, hx, hv⟩
lemma layer_sub_treeNodes (p : List Update) : layer p ⊆ treeNodes p := by
  intro v hv
  rw [mem_treeNodes]
  exact ⟨p.length, le_rfl, v, by rwa [List.take_length], List.prefix_refl _⟩
lemma treeNodes_prefix_closed {p : List Update} {a b : List ℕ} (hb : b ∈ treeNodes p) (hab : a <+: b) :
    a ∈ treeNodes p := by
  rw [mem_treeNodes] at hb ⊢
  obtain ⟨t, ht, x, hx, hv⟩ := hb
  exact ⟨t, ht, x, hx, hab.trans hv⟩
lemma treeNodes_mono {p q : List Update} (h : p <+: q) : treeNodes p ⊆ treeNodes q := by
  intro v hv
  rw [mem_treeNodes] at hv ⊢
  obtain ⟨t, ht, x, hx, hv⟩ := hv
  refine ⟨t, ht.trans h.length_le, x, ?_, hv⟩
  obtain ⟨r, rfl⟩ := h
  rwa [List.take_append_of_le_length ht]
lemma child_of_fork : ∀ (p : List Update) (a : List ℕ) (i : ℕ), WellFormed p →
    a ++ [i] ∈ treeNodes p → ∃ c, (a, c) ∈ p ∧ i < c := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro a i _ h
    rw [treeNodes_nil, Finset.mem_singleton] at h
    simp at h
  | append_singleton p u ih =>
    intro a i hwf h
    obtain ⟨hp, hu, -⟩ := wf_concat.mp hwf
    rw [treeNodes_concat, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨c, hc, hic⟩ := ih a i hp h
      exact ⟨c, List.mem_append_left _ hc, hic⟩
    · rw [mem_ancestors] at h
      obtain ⟨x, hx, hax⟩ := h
      rw [layer_concat, mem_applyUpdate] at hx
      rcases hx with ⟨-, hx⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨c, hc, hic⟩ := ih a i hp (treeNodes_prefix_closed (layer_sub_treeNodes p hx) hax)
        exact ⟨c, List.mem_append_left _ hc, hic⟩
      · rcases List.prefix_concat_iff.mp hax with h | h
        · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
          have hij := List.singleton_inj.mp h'
          subst hij
          exact ⟨u.2, List.mem_append_right _ (List.mem_singleton_self _), hj⟩
        · have := treeNodes_prefix_closed (layer_sub_treeNodes p hu) h
          obtain ⟨c, hc, hic⟩ := ih a i hp this
          exact ⟨c, List.mem_append_left _ hc, hic⟩
lemma fork_children_mem (p : List Update) (a : List ℕ) (c i : ℕ) (hac : (a, c) ∈ p) (hi : i < c) :
    a ++ [i] ∈ treeNodes p := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hac
  have h1 : a ++ [i] ∈ layer (s ++ [(a, c)]) := by
    rw [layer_concat, mem_applyUpdate]; exact Or.inr ⟨i, hi, rfl⟩
  have h2 := layer_sub_treeNodes _ h1
  exact treeNodes_mono (by simp) h2
lemma ports_consecutive (p : List Update) (hp : WellFormed p) (a : List ℕ) (i : ℕ)
    (h : a ++ [i + 1] ∈ treeNodes p) : a ++ [i] ∈ treeNodes p := by
  obtain ⟨c, hc, hic⟩ := child_of_fork p a (i + 1) hp h
  exact fork_children_mem p a c i hc (by omega)
lemma fork_le_width (p : List Update) (W : ℕ) (hp : WellFormed p) (hW : HasWidth W p)
    (a : List ℕ) (c : ℕ) (hac : (a, c) ∈ p) : c ≤ W := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hac
  have hpre : s ++ [(a, c)] <+: s ++ (a, c) :: t := by simp [List.prefix_append]
  have hw := hW _ hpre
  rw [layer_concat] at hw
  have : (Finset.range c).image (fun i => a ++ [i]) ⊆ applyUpdate (layer s) (a, c) := by
    unfold applyUpdate; exact Finset.subset_union_right
  have h2 := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ (by intro x y h; simpa using h), Finset.card_range] at h2
  omega
lemma not_mem_treeNodes_of_ext : ∀ (q : List Update), WellFormed q → ∀ v ∈ layer q, ∀ x : List ℕ,
    v <+: x → v ≠ x → x ∉ treeNodes q := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro _ v hv x hvx hne hx
    simp [layer] at hv
    rw [treeNodes_nil, Finset.mem_singleton] at hx
    subst hv hx; exact hne rfl
  | append_singleton p u ih =>
    intro hwf v hv x hvx hne hx
    obtain ⟨hp, hu, -⟩ := wf_concat.mp hwf
    have A := anti_layer p hp
    have A' := anti_layer _ hwf
    rw [treeNodes_concat, Finset.mem_union] at hx
    rw [layer_concat, mem_applyUpdate] at hv
    rcases hx with hx | hx
    · rcases hv with ⟨hv1, hv2⟩ | ⟨i, hi, rfl⟩
      · exact ih hp v hv2 x hvx hne hx
      · exact ih hp u.1 hu x ((List.prefix_append _ _).trans hvx)
          (by intro h; subst h; have := hvx.length_le; simp at this) hx
    · rw [mem_ancestors] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have hv' : v ∈ layer (p ++ [u]) := by rw [layer_concat, mem_applyUpdate]; exact hv
      have := A' v hv' y hy (hvx.trans hxy)
      subst this
      exact hne (List.IsPrefix.eq_of_length hvx (le_antisymm hvx.length_le hxy.length_le))
lemma card_le_of_cut {A L : Finset (List ℕ)} (hA : Anti A) (hcut : ∀ a ∈ A, ∃ v ∈ L, a <+: v) :
    A.card ≤ L.card := by
  choose! f hf using hcut
  apply Finset.card_le_card_of_injOn f (fun a ha => (hf a ha).1)
  intro a ha b hb hab
  have h1 := (hf a ha).2
  have h2 := (hf b hb).2
  rw [hab] at h1
  rcases prefix_comparable h1 h2 with h | h
  · exact hA a ha b hb h
  · exact (hA b hb a ha h).symm
lemma nodeMass_congr {S S' : Finset (List ℕ)} {μ : List ℕ → ℝ} (hS : S ⊆ S') (hμ : ∀ v ∉ S, μ v = 0)
    (u : List ℕ) : nodeMass S' μ u = nodeMass S μ u := by
  unfold nodeMass
  symm
  apply Finset.sum_subset hS
  intro v _ hv
  rw [hμ v hv]; simp
lemma transport_mono {S S' : Finset (List ℕ)} {μ ν : List ℕ → ℝ} (hS : S ⊆ S')
    (hμ : ∀ v ∉ S, μ v = 0) (hν : ∀ v ∉ S, ν v = 0) : transport S' μ ν = transport S μ ν := by
  unfold transport
  simp_rw [nodeMass_congr hS hμ, nodeMass_congr hS hν]
  symm
  apply Finset.sum_subset
  · intro u hu
    rw [mem_ancestors] at hu ⊢
    obtain ⟨x, hx, h⟩ := hu
    exact ⟨x, hS hx, h⟩
  · intro u _ hu
    have h0 : ∀ ρ : List ℕ → ℝ, (∀ v ∉ S, ρ v = 0) → nodeMass S ρ u = 0 := by
      intro ρ hρ
      unfold nodeMass
      apply Finset.sum_eq_zero
      intro v hv
      split_ifs with h
      · exact absurd (mem_ancestors.mpr ⟨v, hv, h⟩) hu
      · rfl
    rw [h0 μ hμ, h0 ν hν]; simp
lemma transport_congr {S₁ S₂ : Finset (List ℕ)} {μ ν : List ℕ → ℝ}
    (hμ₁ : ∀ v ∉ S₁, μ v = 0) (hν₁ : ∀ v ∉ S₁, ν v = 0)
    (hμ₂ : ∀ v ∉ S₂, μ v = 0) (hν₂ : ∀ v ∉ S₂, ν v = 0) : transport S₁ μ ν = transport S₂ μ ν := by
  rw [← transport_mono (S' := S₁ ∪ S₂) Finset.subset_union_left hμ₁ hν₁,
    ← transport_mono (S' := S₁ ∪ S₂) Finset.subset_union_right hμ₂ hν₂]
lemma transport_triangle (S : Finset (List ℕ)) (μ ν ρ : List ℕ → ℝ) :
    transport S μ ρ ≤ transport S μ ν + transport S ν ρ := by
  unfold transport
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  exact abs_sub_le _ _ _
lemma transport_self (S : Finset (List ℕ)) (μ : List ℕ → ℝ) : transport S μ μ = 0 := by
  unfold transport; simp
lemma cost_concat (x : FracAlg) (p : List Update) (u : Update) :
    cost x (p ++ [u]) = cost x p + transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
  unfold cost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [take_concat_le p u t (by omega), take_concat_le p u (t + 1) (by omega)]
  · rw [take_concat_le p u p.length le_rfl, List.take_length, List.take_of_length_le (by simp)]
def Supp (x : FracAlg) (H : List Update) : Prop := ∀ q, q <+: H → ∀ v ∉ layer q, x q v = 0
lemma segment_cost (x : FracAlg) (Q : List Update) : ∀ seg : List Update, Supp x (Q ++ seg) →
    ∀ S : Finset (List ℕ), (∀ v ∉ S, x Q v = 0) → (∀ v ∉ S, x (Q ++ seg) v = 0) →
    transport S (x Q) (x (Q ++ seg)) ≤ cost x (Q ++ seg) - cost x Q := by
  intro seg
  induction seg using List.reverseRecOn with
  | nil => intro _ S _ _; simp [transport_self]
  | append_singleton seg v ih =>
    intro hs S h1 h2
    rw [← List.append_assoc] at hs h2 ⊢
    have hs' : Supp x (Q ++ seg) := fun q hq => hs q (hq.trans (List.prefix_append _ _))
    have hQ : ∀ w ∉ layer Q, x Q w = 0 := hs Q (by simp)
    have hm : ∀ w ∉ layer (Q ++ seg), x (Q ++ seg) w = 0 := hs' _ (List.prefix_refl _)
    have he : ∀ w ∉ layer (Q ++ seg ++ [v]), x (Q ++ seg ++ [v]) w = 0 := hs _ (List.prefix_refl _)
    set U := S ∪ layer Q ∪ layer (Q ++ seg) ∪ layer (Q ++ seg ++ [v])
    have sub : ∀ (A : Finset (List ℕ)) (μ : List ℕ → ℝ), A ⊆ U → (∀ w ∉ A, μ w = 0) → ∀ w ∉ U, μ w = 0 :=
      fun A μ hA hμ w hw => hμ w (fun h => hw (hA h))
    have hU1 : ∀ w ∉ U, x Q w = 0 := sub S _ (by intro a; simp [U]; tauto) h1
    have hU2 : ∀ w ∉ U, x (Q ++ seg) w = 0 := sub _ _ (by intro a; simp [U]; tauto) hm
    have hU3 : ∀ w ∉ U, x (Q ++ seg ++ [v]) w = 0 := sub S _ (by intro a; simp [U]; tauto) h2
    rw [transport_congr h1 h2 hU1 hU3]
    have t1 := transport_triangle U (x Q) (x (Q ++ seg)) (x (Q ++ seg ++ [v]))
    have hi := ih hs' U hU1 hU2
    rw [cost_concat]
    have hlast : transport U (x (Q ++ seg)) (x (Q ++ seg ++ [v])) =
        transport (layer (Q ++ seg) ∪ layer (Q ++ seg ++ [v])) (x (Q ++ seg)) (x (Q ++ seg ++ [v])) := by
      apply transport_congr hU2 hU3
      · intro w hw; exact hm w (fun h => hw (Finset.mem_union_left _ h))
      · intro w hw; exact he w (fun h => hw (Finset.mem_union_right _ h))
    linarith
end CollectiveTreeExploration.Async.LB.LazyAux


namespace CollectiveTreeExploration.Async.LB.LazyAux
open CollectiveTreeExploration.Async.LB
open Classical
def Live (L : Finset (List ℕ)) (a : List ℕ) : Prop := ∃ v ∈ L, a <+: v
def LazyP (z' : FracAlg) (H : List Update) : Prop :=
  ∀ q u, q ++ [u] <+: H → 1 ≤ u.2 → 0 < z' q u.1
lemma lazy_nil (z' : FracAlg) : LazyP z' [] := by
  intro q u h; have := h.length_le; simp at this
lemma lazy_concat {z' : FracAlg} {H : List Update} {u : Update} :
    LazyP z' (H ++ [u]) ↔ LazyP z' H ∧ (1 ≤ u.2 → 0 < z' H u.1) := by
  constructor
  · intro h
    exact ⟨fun q v hq => h q v (hq.trans (List.prefix_append _ _)), h H u (List.prefix_refl _)⟩
  · rintro ⟨h1, h2⟩ q v hq
    rcases List.prefix_concat_iff.mp hq with h | h
    · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      have := List.singleton_inj.mp h'
      subst this
      exact h2
    · exact h1 q v h
lemma applyUpdate_del (L : Finset (List ℕ)) (a : List ℕ) : applyUpdate L (a, 0) = L.erase a := by
  unfold applyUpdate; simp
def delSeg (ds : List (List ℕ)) : List Update := ds.map (fun a => (a, 0))
lemma delSeg_concat (ds : List (List ℕ)) (a : List ℕ) : delSeg (ds ++ [a]) = delSeg ds ++ [(a, 0)] := by
  simp [delSeg]
lemma del_seg (z' : FracAlg) (W : ℕ) (Q : List Update) (hQ : WellFormed Q) (hW : HasWidth W Q)
    (hL : LazyP z' Q) : ∀ ds : List (List ℕ), ds.Nodup → (∀ a ∈ ds, a ∈ layer Q) →
    (∃ b ∈ layer Q, b ∉ ds) →
    WellFormed (Q ++ delSeg ds) ∧ HasWidth W (Q ++ delSeg ds) ∧ LazyP z' (Q ++ delSeg ds) ∧
      layer (Q ++ delSeg ds) = layer Q \ ds.toFinset ∧ treeNodes (Q ++ delSeg ds) = treeNodes Q := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro _ _ _; simp [delSeg, hQ, hW, hL]
  | append_singleton ds a ih =>
    intro hnd hmem hb
    have hnd' : ds.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have ha : a ∉ ds := by
      rw [List.nodup_append] at hnd; simp at hnd; tauto
    obtain ⟨b, hbQ, hbds⟩ := hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnd' (fun x hx => hmem x (List.mem_append_left _ hx))
      ⟨b, hbQ, fun h => hbds (List.mem_append_left _ h)⟩
    rw [delSeg_concat, ← List.append_assoc]
    have hlay : layer (Q ++ delSeg ds ++ [(a, 0)]) = layer Q \ (ds ++ [a]).toFinset := by
      rw [layer_concat, h4, applyUpdate_del]
      ext x; simp [Finset.mem_sdiff]; tauto
    have hne : (layer (Q ++ delSeg ds ++ [(a, 0)])).Nonempty := by
      rw [hlay]; exact ⟨b, Finset.mem_sdiff.mpr ⟨hbQ, by simp at hbds ⊢; tauto⟩⟩
    refine ⟨wf_concat.mpr ⟨h1, ?_, hne⟩, width_concat.mpr ⟨h2, ?_⟩, lazy_concat.mpr ⟨h3, by simp⟩,
      hlay, ?_⟩
    · rw [h4]; exact Finset.mem_sdiff.mpr ⟨hmem a (by simp), by simpa using ha⟩
    · rw [hlay]
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hW Q (List.prefix_refl _))
    · rw [treeNodes_concat, h5]
      apply Finset.union_eq_left.mpr
      intro x hx
      rw [mem_ancestors] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rw [hlay] at hy
      exact treeNodes_prefix_closed (layer_sub_treeNodes Q (Finset.mem_sdiff.mp hy).1) hxy
lemma exists_not_child (p : List Update) (f : List ℕ) : ∃ i, f ++ [i] ∉ treeNodes p := by
  by_contra h
  push Not at h
  have : Set.Infinite ((treeNodes p : Set (List ℕ))) :=
    Set.infinite_of_injective_forall_mem (f := fun i : ℕ => f ++ [i]) (by intro a b h; simpa using h) h
  exact this (Finset.finite_toSet _)
noncomputable def cnt (p : List Update) (f : List ℕ) : ℕ := Nat.find (exists_not_child p f)
lemma lt_cnt_iff (p : List Update) (hp : WellFormed p) (f : List ℕ) (i : ℕ) :
    i < cnt p f ↔ f ++ [i] ∈ treeNodes p := by
  constructor
  · intro h
    have := Nat.find_min (exists_not_child p f) h
    simpa using this
  · intro h
    by_contra hc
    push Not at hc
    have hs := Nat.find_spec (exists_not_child p f)
    have key : ∀ d, f ++ [cnt p f + d] ∈ treeNodes p → False := by
      intro d
      induction d with
      | zero => intro h0; exact hs h0
      | succ d ihd =>
        intro hd
        exact ihd (ports_consecutive p hp f _ (by rw [← Nat.add_assoc] at hd; exact hd))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    exact key d h
noncomputable def deadIdx (L : Finset (List ℕ)) (f : List ℕ) (c : ℕ) : List ℕ :=
  (List.range c).filter (fun i => ¬ Live L (f ++ [i]))
noncomputable def deadList (L : Finset (List ℕ)) (f : List ℕ) (c : ℕ) : List (List ℕ) :=
  (deadIdx L f c).map (fun i => f ++ [i])
noncomputable def unfreezeSeg (p : List Update) (f : List ℕ) : List Update :=
  (f, cnt p f) :: delSeg (deadList (layer p) f (cnt p f))
def Frozen (z' : FracAlg) (L : Finset (List ℕ)) (H : List Update) (f : List ℕ) : Prop :=
  f ∈ layer H ∧ f ∉ L ∧ 0 < z' H f
structure Inv (z' : FracAlg) (w : ℕ) (p : List Update) (H : List Update) : Prop where
  wf : WellFormed H
  width : HasWidth (2 * w) H
  lazy : LazyP z' H
  live : ∀ a ∈ layer H, Live (layer p) a
  cover : ∀ v ∈ layer p, ∃ a ∈ layer H, a <+: v
  tree : treeNodes H ⊆ treeNodes p
lemma eq_append_cons_of_prefix {f v : List ℕ} (h : f <+: v) (hne : f ≠ v) :
    ∃ j r, v = f ++ j :: r := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hne
  | cons j r => exact ⟨j, r, rfl⟩
lemma unfreeze_inv (z' : FracAlg) (w : ℕ) (p : List Update) (hp : WellFormed p) (hpw : HasWidth w p)
    (H : List Update) (hI : Inv z' w p H) (f : List ℕ) (hf : Frozen z' (layer p) H f) :
    Inv z' w p (H ++ unfreezeSeg p f) ∧
      (treeNodes p \ treeNodes (H ++ unfreezeSeg p f)).card < (treeNodes p \ treeNodes H).card := by
  obtain ⟨hfH, hfp, hfpos⟩ := hf
  set c := cnt p f with hc
  have AH := anti_layer H hI.wf
  have Ap := anti_layer p hp
  obtain ⟨v, hv, hfv⟩ := hI.live f hfH
  have hfv' : f ≠ v := by rintro rfl; exact hfp hv
  obtain ⟨j, r, hvj⟩ := eq_append_cons_of_prefix hfv hfv'
  have hjv : f ++ [j] <+: v := by rw [hvj]; exact ⟨r, by simp⟩
  have hjT : f ++ [j] ∈ treeNodes p := treeNodes_prefix_closed (layer_sub_treeNodes p hv) hjv
  have hjc : j < c := (lt_cnt_iff p hp f j).mpr hjT
  have hc1 : 1 ≤ c := by omega
  have hcw : c ≤ w := by
    have h1 : f ++ [c - 1] ∈ treeNodes p := (lt_cnt_iff p hp f (c - 1)).mp (by omega)
    obtain ⟨c', hc', hlt⟩ := child_of_fork p f (c - 1) hp h1
    have := fork_le_width p w hp hpw f c' hc'
    omega
  have hcardH : (layer H).card ≤ w :=
    (card_le_of_cut AH hI.live).trans (hpw p (List.prefix_refl _))
  set Q1 := H ++ [(f, c)] with hQ1
  have hlayQ1 : ∀ x, x ∈ layer Q1 ↔ (x ≠ f ∧ x ∈ layer H) ∨ ∃ i < c, f ++ [i] = x := by
    intro x; rw [hQ1, layer_concat, mem_applyUpdate]
  have hjQ1 : f ++ [j] ∈ layer Q1 := (hlayQ1 _).mpr (Or.inr ⟨j, hjc, rfl⟩)
  have hwfQ1 : WellFormed Q1 := wf_concat.mpr ⟨hI.wf, hfH, ⟨_, hjQ1⟩⟩
  have hcardQ1 : (layer Q1).card ≤ 2 * w := by
    rw [hQ1, layer_concat]
    unfold applyUpdate
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_erase_of_mem hfH]
    refine (Nat.add_le_add_left (Finset.card_image_le) _).trans ?_
    simp only [Finset.card_range]
    omega
  have hwQ1 : HasWidth (2 * w) Q1 := width_concat.mpr ⟨hI.width, hcardQ1⟩
  have hlQ1 : LazyP z' Q1 := lazy_concat.mpr ⟨hI.lazy, fun _ => hfpos⟩
  set ds := deadList (layer p) f c with hds
  have hmemds : ∀ x, x ∈ ds ↔ ∃ i < c, ¬ Live (layer p) (f ++ [i]) ∧ f ++ [i] = x := by
    intro x
    simp [hds, deadList, deadIdx, List.mem_filter, and_assoc]
  have hnd : ds.Nodup := by
    apply List.Nodup.map (by intro a b h; simpa using h)
    exact (List.nodup_range).filter _
  have hdsQ : ∀ a ∈ ds, a ∈ layer Q1 := by
    intro a ha
    obtain ⟨i, hi, -, rfl⟩ := (hmemds a).mp ha
    exact (hlayQ1 _).mpr (Or.inr ⟨i, hi, rfl⟩)
  have hjnd : f ++ [j] ∉ ds := by
    intro h
    obtain ⟨i, -, hdead, hi⟩ := (hmemds _).mp h
    rw [hi] at hdead
    exact hdead ⟨v, hv, hjv⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := del_seg z' (2 * w) Q1 hwfQ1 hwQ1 hlQ1 ds hnd hdsQ ⟨_, hjQ1, hjnd⟩
  have hseg : H ++ unfreezeSeg p f = Q1 ++ delSeg ds := by
    simp [hQ1, unfreezeSeg, hds, hc]
  rw [hseg]
  have hlayF : ∀ x, x ∈ layer (Q1 ++ delSeg ds) ↔ x ∈ layer Q1 ∧ x ∉ ds := by
    intro x; rw [h4]; simp [Finset.mem_sdiff]
  have htreeQ1 : treeNodes Q1 ⊆ treeNodes p := by
    rw [hQ1, treeNodes_concat]
    apply Finset.union_subset hI.tree
    intro x hx
    rw [mem_ancestors] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    apply treeNodes_prefix_closed _ hxy
    rcases (hlayQ1 y).mp hy with ⟨-, hy⟩ | ⟨i, hi, rfl⟩
    · exact hI.tree (layer_sub_treeNodes H hy)
    · exact (lt_cnt_iff p hp f i).mp hi
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨ha1, ha2⟩ := (hlayF a).mp ha
    rcases (hlayQ1 a).mp ha1 with ⟨-, ha⟩ | ⟨i, hi, rfl⟩
    · exact hI.live a ha
    · by_contra hdead
      exact ha2 ((hmemds _).mpr ⟨i, hi, hdead, rfl⟩)
  · intro x hx
    obtain ⟨a, ha, hax⟩ := hI.cover x hx
    by_cases haf : a = f
    · subst haf
      have hxne : a ≠ x := by rintro rfl; exact hfp hx
      obtain ⟨j', r', hx'⟩ := eq_append_cons_of_prefix hax hxne
      have hj'x : a ++ [j'] <+: x := by rw [hx']; exact ⟨r', by simp⟩
      have hj'c : j' < c := (lt_cnt_iff p hp a j').mpr
        (treeNodes_prefix_closed (layer_sub_treeNodes p hx) hj'x)
      refine ⟨a ++ [j'], (hlayF _).mpr ⟨(hlayQ1 _).mpr (Or.inr ⟨j', hj'c, rfl⟩), ?_⟩, hj'x⟩
      intro h
      obtain ⟨i, -, hdead, hi⟩ := (hmemds _).mp h
      rw [hi] at hdead
      exact hdead ⟨x, hx, hj'x⟩
    · refine ⟨a, (hlayF a).mpr ⟨(hlayQ1 a).mpr (Or.inl ⟨haf, ha⟩), ?_⟩, hax⟩
      intro h
      obtain ⟨i, -, -, hi⟩ := (hmemds _).mp h
      have := AH f hfH a ha (by rw [← hi]; exact List.prefix_append _ _)
      exact haf this.symm
  · rw [h5]; exact htreeQ1
  · rw [h5]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (le_refl _) (by
      rw [hQ1, treeNodes_concat]; exact Finset.subset_union_left))]
    refine ⟨f ++ [0], ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨(lt_cnt_iff p hp f 0).mp hc1, ?_⟩
      exact not_mem_treeNodes_of_ext H hI.wf f hfH _ (List.prefix_append _ _) (by simp)
    · rw [Finset.mem_sdiff]; push Not; intro _
      rw [hQ1, treeNodes_concat]
      apply Finset.mem_union_right
      rw [mem_ancestors]
      exact ⟨f ++ [0], (hlayQ1 _).mpr (Or.inr ⟨0, hc1, rfl⟩), List.prefix_refl _⟩
end CollectiveTreeExploration.Async.LB.LazyAux


namespace CollectiveTreeExploration.Async.LB.LazyAux
open CollectiveTreeExploration.Async.LB
open Classical
noncomputable def baseSeg (z' : FracAlg) (p H : List Update) (u : Update) : List Update :=
  if 1 ≤ u.2 then (if u.1 ∈ layer H ∧ 0 < z' H u.1 then [u] else [])
  else if u.1 ∈ layer H then [u]
  else if h : ∃ g ∈ layer H, g <+: u.1 ∧ ¬ Live (layer (p ++ [u])) g then [(h.choose, 0)] else []
lemma width_of_live {w : ℕ} {L : Finset (List ℕ)} (hL : L.card ≤ w) {H : List Update}
    (hwf : WellFormed H) (hlive : ∀ a ∈ layer H, Live L a) : (layer H).card ≤ 2 * w :=
  (card_le_of_cut (anti_layer H hwf) hlive).trans (by omega)
lemma base_inv (z' : FracAlg) (w : ℕ) (p : List Update) (u : Update)
    (hp : WellFormed (p ++ [u])) (hpw : HasWidth w (p ++ [u])) (H : List Update)
    (hI : Inv z' w p H) : Inv z' w (p ++ [u]) (H ++ baseSeg z' p H u) := by
  obtain ⟨hp0, hu, hne⟩ := wf_concat.mp hp
  have hcard : (layer (p ++ [u])).card ≤ w := hpw _ (List.prefix_refl _)
  have AH := anti_layer H hI.wf
  have Ap := anti_layer p hp0
  have hL' : ∀ x, x ∈ layer (p ++ [u]) ↔ (x ≠ u.1 ∧ x ∈ layer p) ∨ ∃ i < u.2, u.1 ++ [i] = x := by
    intro x; rw [layer_concat, mem_applyUpdate]
  have htm : treeNodes p ⊆ treeNodes (p ++ [u]) := treeNodes_mono (List.prefix_append _ _)
  have hlayp : layer (p ++ [u]) ⊆ treeNodes (p ++ [u]) := layer_sub_treeNodes _
  unfold baseSeg
  by_cases h1 : 1 ≤ u.2
  · rw [if_pos h1]
    by_cases h2 : u.1 ∈ layer H ∧ 0 < z' H u.1
    · rw [if_pos h2]
      have hlay : ∀ x, x ∈ layer (H ++ [u]) ↔ (x ≠ u.1 ∧ x ∈ layer H) ∨ ∃ i < u.2, u.1 ++ [i] = x := by
        intro x; rw [layer_concat, mem_applyUpdate]
      have hwf : WellFormed (H ++ [u]) :=
        wf_concat.mpr ⟨hI.wf, h2.1, ⟨u.1 ++ [0], (hlay _).mpr (Or.inr ⟨0, h1, rfl⟩)⟩⟩
      have hlive : ∀ a ∈ layer (H ++ [u]), Live (layer (p ++ [u])) a := by
        intro a ha
        rcases (hlay a).mp ha with ⟨ha1, ha2⟩ | ⟨i, hi, rfl⟩
        · obtain ⟨v, hv, hav⟩ := hI.live a ha2
          by_cases hvu : v = u.1
          · subst hvu; exact absurd (AH a ha2 _ h2.1 hav) ha1
          · exact ⟨v, (hL' v).mpr (Or.inl ⟨hvu, hv⟩), hav⟩
        · exact ⟨_, (hL' _).mpr (Or.inr ⟨i, hi, rfl⟩), List.prefix_refl _⟩
      refine ⟨hwf, width_concat.mpr ⟨hI.width, width_of_live hcard hwf hlive⟩,
        lazy_concat.mpr ⟨hI.lazy, fun _ => h2.2⟩, hlive, ?_, ?_⟩
      · intro v hv
        rcases (hL' v).mp hv with ⟨hv1, hv2⟩ | ⟨i, hi, rfl⟩
        · obtain ⟨a, ha, hav⟩ := hI.cover v hv2
          by_cases hau : a = u.1
          · rw [hau] at hav; exact absurd (Ap u.1 hu v hv2 hav).symm hv1
          · exact ⟨a, (hlay a).mpr (Or.inl ⟨hau, ha⟩), hav⟩
        · exact ⟨_, (hlay _).mpr (Or.inr ⟨i, hi, rfl⟩), List.prefix_refl _⟩
      · rw [treeNodes_concat]
        apply Finset.union_subset (hI.tree.trans htm)
        intro x hx
        rw [mem_ancestors] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        apply treeNodes_prefix_closed _ hxy
        rcases (hlay y).mp hy with ⟨-, hy⟩ | ⟨i, hi, rfl⟩
        · exact htm (hI.tree (layer_sub_treeNodes H hy))
        · exact hlayp ((hL' _).mpr (Or.inr ⟨i, hi, rfl⟩))
    · rw [if_neg h2, List.append_nil]
      refine ⟨hI.wf, hI.width, hI.lazy, ?_, ?_, hI.tree.trans htm⟩
      · intro a ha
        obtain ⟨v, hv, hav⟩ := hI.live a ha
        by_cases hvu : v = u.1
        · rw [hvu] at hav
          exact ⟨u.1 ++ [0], (hL' _).mpr (Or.inr ⟨0, h1, rfl⟩), hav.trans (List.prefix_append _ _)⟩
        · exact ⟨v, (hL' v).mpr (Or.inl ⟨hvu, hv⟩), hav⟩
      · intro v hv
        rcases (hL' v).mp hv with ⟨-, hv2⟩ | ⟨i, hi, rfl⟩
        · exact hI.cover v hv2
        · obtain ⟨a, ha, hau⟩ := hI.cover u.1 hu
          exact ⟨a, ha, hau.trans (List.prefix_append _ _)⟩
  · rw [if_neg h1]
    have h0 : u.2 = 0 := by omega
    have hL'' : ∀ x, x ∈ layer (p ++ [u]) ↔ x ≠ u.1 ∧ x ∈ layer p := by
      intro x; rw [hL' x]; constructor
      · rintro (h | ⟨i, hi, -⟩); exact h; omega
      · exact Or.inl
    have hcov' : ∀ v ∈ layer (p ++ [u]), v ∈ layer p := fun v hv => ((hL'' v).mp hv).2
    by_cases h3 : u.1 ∈ layer H
    · rw [if_pos h3]
      have hlay : ∀ x, x ∈ layer (H ++ [u]) ↔ x ≠ u.1 ∧ x ∈ layer H := by
        intro x; rw [layer_concat, mem_applyUpdate]; constructor
        · rintro (h | ⟨i, hi, -⟩); exact h; omega
        · exact Or.inl
      have hcov : ∀ v ∈ layer (p ++ [u]), ∃ a ∈ layer (H ++ [u]), a <+: v := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := (hL'' v).mp hv
        obtain ⟨a, ha, hav⟩ := hI.cover v hv2
        by_cases hau : a = u.1
        · rw [hau] at hav; exact absurd (Ap u.1 hu v hv2 hav).symm hv1
        · exact ⟨a, (hlay a).mpr ⟨hau, ha⟩, hav⟩
      obtain ⟨v0, hv0⟩ := hne
      obtain ⟨a0, ha0, -⟩ := hcov v0 hv0
      have hwf : WellFormed (H ++ [u]) := wf_concat.mpr ⟨hI.wf, h3, ⟨a0, ha0⟩⟩
      have hlive : ∀ a ∈ layer (H ++ [u]), Live (layer (p ++ [u])) a := by
        intro a ha
        obtain ⟨ha1, ha2⟩ := (hlay a).mp ha
        obtain ⟨v, hv, hav⟩ := hI.live a ha2
        by_cases hvu : v = u.1
        · subst hvu; exact absurd (AH a ha2 _ h3 hav) ha1
        · exact ⟨v, (hL'' v).mpr ⟨hvu, hv⟩, hav⟩
      refine ⟨hwf, width_concat.mpr ⟨hI.width, width_of_live hcard hwf hlive⟩,
        lazy_concat.mpr ⟨hI.lazy, fun h => absurd h h1⟩, hlive, hcov, ?_⟩
      rw [treeNodes_concat]
      apply Finset.union_subset (hI.tree.trans htm)
      intro x hx
      rw [mem_ancestors] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact htm (hI.tree (treeNodes_prefix_closed (layer_sub_treeNodes H ((hlay y).mp hy).2) hxy))
    · rw [if_neg h3]
      by_cases h4 : ∃ g ∈ layer H, g <+: u.1 ∧ ¬ Live (layer (p ++ [u])) g
      · rw [dif_pos h4]
        obtain ⟨hg1, hg2, hg3⟩ := h4.choose_spec
        set g := h4.choose
        have hlay : ∀ x, x ∈ layer (H ++ [(g, 0)]) ↔ x ≠ g ∧ x ∈ layer H := by
          intro x; rw [layer_concat, applyUpdate_del, Finset.mem_erase]
        have hcov : ∀ v ∈ layer (p ++ [u]), ∃ a ∈ layer (H ++ [(g, 0)]), a <+: v := by
          intro v hv
          obtain ⟨a, ha, hav⟩ := hI.cover v (hcov' v hv)
          by_cases hag : a = g
          · subst hag; exact absurd ⟨v, hv, hav⟩ hg3
          · exact ⟨a, (hlay a).mpr ⟨hag, ha⟩, hav⟩
        obtain ⟨v0, hv0⟩ := hne
        obtain ⟨a0, ha0, -⟩ := hcov v0 hv0
        have hwf : WellFormed (H ++ [(g, 0)]) := wf_concat.mpr ⟨hI.wf, hg1, ⟨a0, ha0⟩⟩
        have hlive : ∀ a ∈ layer (H ++ [(g, 0)]), Live (layer (p ++ [u])) a := by
          intro a ha
          obtain ⟨ha1, ha2⟩ := (hlay a).mp ha
          obtain ⟨v, hv, hav⟩ := hI.live a ha2
          by_cases hvu : v = u.1
          · subst hvu
            rcases prefix_comparable hav hg2 with h | h
            · exact absurd (AH a ha2 g hg1 h) ha1
            · exact absurd (AH g hg1 a ha2 h).symm ha1
          · exact ⟨v, (hL'' v).mpr ⟨hvu, hv⟩, hav⟩
        refine ⟨hwf, width_concat.mpr ⟨hI.width, width_of_live hcard hwf hlive⟩,
          lazy_concat.mpr ⟨hI.lazy, fun h => by simp at h⟩, hlive, hcov, ?_⟩
        rw [treeNodes_concat]
        apply Finset.union_subset (hI.tree.trans htm)
        intro x hx
        rw [mem_ancestors] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        exact htm (hI.tree (treeNodes_prefix_closed (layer_sub_treeNodes H ((hlay y).mp hy).2) hxy))
      · rw [dif_neg h4, List.append_nil]
        refine ⟨hI.wf, hI.width, hI.lazy, ?_, fun v hv => hI.cover v (hcov' v hv), hI.tree.trans htm⟩
        intro a ha
        obtain ⟨v, hv, hav⟩ := hI.live a ha
        by_cases hvu : v = u.1
        · subst hvu
          by_contra hl
          exact h4 ⟨a, ha, hav, hl⟩
        · exact ⟨v, (hL'' v).mpr ⟨hvu, hv⟩, hav⟩
noncomputable def loop (z' : FracAlg) (p : List Update) : ℕ → List Update → List Update
  | 0, H => H
  | n + 1, H => if h : ∃ f, Frozen z' (layer p) H f then loop z' p n (H ++ unfreezeSeg p h.choose) else H
lemma loop_spec (z' : FracAlg) (w : ℕ) (p : List Update) (hp : WellFormed p) (hpw : HasWidth w p) :
    ∀ n H, Inv z' w p H → (treeNodes p \ treeNodes H).card < n →
      Inv z' w p (loop z' p n H) ∧ (∀ f, ¬ Frozen z' (layer p) (loop z' p n H) f) ∧ H <+: loop z' p n H := by
  intro n
  induction n with
  | zero => intro H _ h; omega
  | succ n ih =>
    intro H hI hc
    unfold loop
    by_cases h : ∃ f, Frozen z' (layer p) H f
    · rw [dif_pos h]
      obtain ⟨hI', hlt⟩ := unfreeze_inv z' w p hp hpw H hI h.choose h.choose_spec
      obtain ⟨a, b, c⟩ := ih _ hI' (by omega)
      exact ⟨a, b, (List.prefix_append _ _).trans c⟩
    · rw [dif_neg h]
      push Not at h
      exact ⟨hI, h, List.prefix_refl _⟩
noncomputable def stepSim (z' : FracAlg) (p H : List Update) (u : Update) : List Update :=
  loop z' (p ++ [u]) ((treeNodes (p ++ [u])).card + 1) (H ++ baseSeg z' p H u)
noncomputable def simAux (z' : FracAlg) (h : List Update) : List Update × List Update :=
  h.foldl (fun st u => (st.1 ++ [u], stepSim z' st.1 st.2 u)) ([], [])
noncomputable def sim (z' : FracAlg) (h : List Update) : List Update := (simAux z' h).2
lemma simAux_fst (z' : FracAlg) (h : List Update) : (simAux z' h).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton p u ih =>
    unfold simAux at ih ⊢
    rw [List.foldl_append]
    simp [ih]
lemma sim_nil (z' : FracAlg) : sim z' [] = [] := rfl
lemma sim_concat (z' : FracAlg) (p : List Update) (u : Update) :
    sim z' (p ++ [u]) = stepSim z' p (sim z' p) u := by
  have := simAux_fst z' p
  unfold sim simAux at *
  rw [List.foldl_append]
  simp [this]
lemma sim_spec (z' : FracAlg) (w : ℕ) (hw : 1 ≤ w) : ∀ h : List Update, WellFormed h → HasWidth w h →
    Inv z' w h (sim z' h) ∧ ∀ f, ¬ Frozen z' (layer h) (sim z' h) f := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [sim_nil]
    refine ⟨⟨wf_nil, width_nil _ (by omega), lazy_nil z', ?_, ?_, le_rfl⟩, ?_⟩
    · intro a ha; exact ⟨a, ha, List.prefix_refl _⟩
    · intro v hv; exact ⟨v, hv, List.prefix_refl _⟩
    · rintro f ⟨h1, h2, -⟩; exact h2 h1
  | append_singleton p u ih =>
    intro hwf hW
    have hp := (wf_concat.mp hwf).1
    have hpW := (width_concat.mp hW).1
    obtain ⟨hI, -⟩ := ih hp hpW
    have hB := base_inv z' w p u hwf hW _ hI
    rw [sim_concat]
    unfold stepSim
    obtain ⟨a, b, -⟩ := loop_spec z' w (p ++ [u]) hwf hW _ _ hB
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset))
    exact ⟨a, b⟩
lemma sim_prefix (z' : FracAlg) (w : ℕ) (p : List Update) (u : Update) (hwf : WellFormed (p ++ [u]))
    (hW : HasWidth w (p ++ [u])) (hw : 1 ≤ w) : sim z' p <+: sim z' (p ++ [u]) := by
  have hp := (wf_concat.mp hwf).1
  have hpW := (width_concat.mp hW).1
  obtain ⟨hI, -⟩ := sim_spec z' w hw p hp hpW
  have hB := base_inv z' w p u hwf hW _ hI
  rw [sim_concat]
  unfold stepSim
  obtain ⟨-, -, c⟩ := loop_spec z' w (p ++ [u]) hwf hW _ _ hB
    (Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset))
  exact (List.prefix_append _ _).trans c
end CollectiveTreeExploration.Async.LB.LazyAux


open CollectiveTreeExploration.Async
open CollectiveTreeExploration.Async.LB
open CollectiveTreeExploration.Async.LB.LazyAux
theorem solution (w : ℕ) (hw : 1 ≤ w) (C : ℝ) (hC : 0 ≤ C) (z' : LB.FracAlg)
    (hz' : LB.FeasibleW (2 * w) z')
    (hlazy : ∀ h : List LB.Update, LB.WellFormed h → LB.HasWidth (2 * w) h →
      (∀ (p : List LB.Update) (u : LB.Update), p ++ [u] <+: h → 1 ≤ u.2 → 0 < z' p u.1) →
      LB.cost z' h ≤ C * (LB.depth h : ℝ)) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧ LB.Competitive w C z := by
  classical
  let z : FracAlg := fun h => z' (sim z' h)
  have hfeas : ∀ h, WellFormed h → HasWidth w h → IsConfig (layer h) (z h) := by
    intro h hh hW
    obtain ⟨hI, hfr⟩ := sim_spec z' w hw h hh hW
    obtain ⟨c1, c2, c3⟩ := hz' (sim z' h) hI.wf hI.width
    have hzero : ∀ v, v ∉ layer h → z' (sim z' h) v = 0 := by
      intro v hv
      by_cases hvs : v ∈ layer (sim z' h)
      · have := hfr v
        unfold Frozen at this
        push Not at this
        exact le_antisymm (this hvs hv) (c1 v)
      · exact c2 v hvs
    refine ⟨c1, hzero, ?_⟩
    rw [← c3]
    show ∑ v ∈ layer h, z' (sim z' h) v = ∑ v ∈ layer (sim z' h), z' (sim z' h) v
    have e1 : ∑ v ∈ layer h, z' (sim z' h) v = ∑ v ∈ layer h ∪ layer (sim z' h), z' (sim z' h) v :=
      Finset.sum_subset Finset.subset_union_left (fun v _ hv => hzero v hv)
    have e2 : ∑ v ∈ layer (sim z' h), z' (sim z' h) v = ∑ v ∈ layer h ∪ layer (sim z' h), z' (sim z' h) v :=
      Finset.sum_subset Finset.subset_union_right (fun v _ hv => c2 v hv)
    rw [e1, e2]
  refine ⟨z, hfeas, ?_⟩
  have hsupp : ∀ h, WellFormed h → HasWidth w h → Supp z' (sim z' h) := by
    intro h hh hW q hq
    obtain ⟨hI, -⟩ := sim_spec z' w hw h hh hW
    exact (hz' q (wf_prefix hI.wf hq) (width_prefix hI.width hq)).2.1
  have hcost : ∀ h, WellFormed h → HasWidth w h → cost z h ≤ cost z' (sim z' h) := by
    intro h
    induction h using List.reverseRecOn with
    | nil => intro _ _; rw [sim_nil]; simp [cost]
    | append_singleton p u ih =>
      intro hh hW
      have hp := (wf_concat.mp hh).1
      have hpW := (width_concat.mp hW).1
      have ih' := ih hp hpW
      obtain ⟨E, hE⟩ := sim_prefix z' w p u hh hW hw
      rw [cost_concat]
      have hs := hsupp _ hh hW
      rw [← hE] at hs
      have h1 : ∀ v ∉ layer p ∪ layer (p ++ [u]), z' (sim z' p) v = 0 := by
        intro v hv; exact (hfeas p hp hpW).2.1 v (fun h => hv (Finset.mem_union_left _ h))
      have h2 : ∀ v ∉ layer p ∪ layer (p ++ [u]), z' (sim z' p ++ E) v = 0 := by
        intro v hv
        rw [hE]
        exact (hfeas _ hh hW).2.1 v (fun h => hv (Finset.mem_union_right _ h))
      have := segment_cost z' (sim z' p) E hs _ h1 h2
      show cost z p + transport (layer p ∪ layer (p ++ [u])) (z' (sim z' p)) (z' (sim z' (p ++ [u]))) ≤
        cost z' (sim z' (p ++ [u]))
      rw [← hE] at *
      linarith
  intro h hh hW
  obtain ⟨hI, -⟩ := sim_spec z' w hw h hh hW
  have hc1 := hcost h hh hW
  have hc2 := hlazy (sim z' h) hI.wf hI.width hI.lazy
  have hd : (depth (sim z' h) : ℝ) ≤ depth h := by
    exact_mod_cast Finset.sup_mono hI.tree
  calc cost z h ≤ cost z' (sim z' h) := hc1
    _ ≤ C * depth (sim z' h) := hc2
    _ ≤ C * depth h := mul_le_mul_of_nonneg_left hd hC
