-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.two_heavy_or_central_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:37:57.024462+00:00
-- url     : https://prove2.me/submissions/144a686f-c977-42ee-9eaa-17b292d88a56

import Mathlib

namespace GM5_THC

set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- walk-connected finset -/
def CS (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ S

lemma lift_reach (S : Set V) : ∀ {x y : V} (p : G.Walk x y) (h : ∀ z ∈ p.support, z ∈ S),
    (G.induce S).Reachable ⟨x, h x p.start_mem_support⟩ ⟨y, h y p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj q, h => by
    have h1 : ∀ z ∈ q.support, z ∈ S := fun z hz => h z (by simp [hz])
    refine SimpleGraph.Reachable.trans ?_ (lift_reach S q h1)
    exact SimpleGraph.Adj.reachable (by simpa using hadj)

lemma map_walk (S : Set V) {a b : S} (p : (G.induce S).Walk a b) :
    ∃ q : G.Walk a.1 b.1, ∀ z ∈ q.support, z ∈ S := by
  induction p with
  | @nil u => exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact u.2⟩
  | @cons u v w hadj q ih =>
    obtain ⟨q', hq'⟩ := ih
    refine ⟨.cons (by simpa using hadj) q', ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact u.2
    · exact hq' z hz

lemma map_walk_eq (S : Set V) {a b : S} (p : (G.induce S).Walk a b) :
    ∃ q : G.Walk a.1 b.1, q.support = p.support.map Subtype.val := by
  induction p with
  | @nil u => exact ⟨.nil, by simp⟩
  | @cons u v w hadj q ih =>
    obtain ⟨q', hq'⟩ := ih
    exact ⟨.cons (by simpa using hadj) q', by simp [hq']⟩

lemma cs_iff (S : Finset V) : CS G S ↔ (G.induce (S : Set V)).Connected := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, h⟩
    haveI : Nonempty (S : Set V) := ⟨⟨x0, hx0⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨p, hp⟩ := h x hx y hy
    exact lift_reach G _ p hp
  · intro hc
    obtain ⟨⟨x0, hx0⟩⟩ := hc.nonempty
    refine ⟨⟨x0, hx0⟩, ?_⟩
    intro x hx y hy
    obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨q, hq⟩ := map_walk G _ p
    exact ⟨q, fun z hz => by simpa using hq z hz⟩

lemma cs_union {A B : Finset V} (hA : CS G A) (hB : CS G B)
    (hab : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : CS G (A ∪ B) := by
  obtain ⟨a, ha, b, hb, hadj⟩ := hab
  refine ⟨hA.1.mono Finset.subset_union_left, ?_⟩
  have key : ∀ x ∈ A ∪ B, ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∈ A ∪ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp⟩ := hA.2 x hx a ha
      exact ⟨p, fun z hz => Finset.mem_union_left _ (hp z hz)⟩
    · obtain ⟨p, hp⟩ := hB.2 x hx b hb
      refine ⟨p.append (SimpleGraph.Walk.cons hadj.symm .nil), ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · exact Finset.mem_union_right _ (hp z hz)
      · simp at hz; rcases hz with rfl | rfl
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ ha
  intro x hx y hy
  obtain ⟨p, hp⟩ := key x hx
  obtain ⟨q, hq⟩ := key y hy
  refine ⟨p.append q.reverse, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

lemma cs_star (core : Finset V) (hcore : CS G core) (F : Finset (Finset V))
    (hF : ∀ K ∈ F, CS G K ∧ ∃ a ∈ K, ∃ b ∈ core, G.Adj a b) :
    CS G (core ∪ F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty => simpa using hcore
  | insert K F hK ih =>
    have ih' := ih (fun K' hK' => hF K' (Finset.mem_insert_of_mem hK'))
    obtain ⟨hKc, a, ha, b, hb, hab⟩ := hF K (Finset.mem_insert_self _ _)
    have : core ∪ (insert K F).biUnion id = (core ∪ F.biUnion id) ∪ K := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, id]
      constructor
      · rintro (h | ⟨K', h1 | h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · subst h1; exact Or.inr h2
        · exact Or.inl (Or.inr ⟨K', h1, h2⟩)
      · rintro ((h | ⟨K', h1, h2⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨K', Or.inr h1, h2⟩
        · exact Or.inr ⟨K, Or.inl rfl, h⟩
    rw [this]
    exact cs_union G ih' hKc ⟨b, Finset.mem_union_left _ hb, a, ha, hab.symm⟩

/-- exit lemma -/
lemma exit_edge (F : Finset V) : ∀ {x y : V} (p : G.Walk x y), x ∈ F → y ∉ F →
    ∃ a b, G.Adj a b ∧ a ∈ F ∧ b ∉ F ∧ a ∈ p.support ∧ b ∈ p.support
  | _, _, .nil, hx, hy => absurd hx hy
  | x, _, .cons (v := u) hadj q, hx, hy => by
    by_cases hu : u ∈ F
    · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := exit_edge F q hu hy
      exact ⟨a, b, h1, h2, h3, by simp [h4], by simp [h5]⟩
    · exact ⟨x, u, hadj, hx, hu, by simp, by simp⟩

/-- a walk avoiding `Z` that starts in a closed set stays in it -/
lemma stay_in (Z F : Finset V) (hF : ∀ x ∈ F, ∀ y, G.Adj x y → y ∉ Z → y ∈ F) :
    ∀ {x y : V} (p : G.Walk x y), x ∈ F → (∀ z ∈ p.support, z ∉ Z) → ∀ z ∈ p.support, z ∈ F
  | _, _, .nil, hx, _ => by intro z hz; simp at hz; subst hz; exact hx
  | _, _, .cons hadj q, hx, hZ => by
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact stay_in Z F hF q (hF _ hx _ hadj (hZ _ (by simp))) (fun z hz => hZ z (by simp [hz])) z hz



section comp
open Classical

noncomputable def comp (Z : Finset V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => ∃ p : G.Walk x y, ∀ u ∈ p.support, u ∉ Z)

lemma mem_comp {Z : Finset V} {x y : V} :
    y ∈ comp G Z x ↔ ∃ p : G.Walk x y, ∀ u ∈ p.support, u ∉ Z := by
  simp [comp]

lemma self_mem_comp {Z : Finset V} {x : V} (hx : x ∉ Z) : x ∈ comp G Z x :=
  (mem_comp G).2 ⟨.nil, by simpa using hx⟩

lemma not_mem_of_comp {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : y ∉ Z := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  exact hp y p.end_mem_support

lemma comp_closed {Z : Finset V} {x : V} : ∀ y ∈ comp G Z x, ∀ u, G.Adj y u → u ∉ Z →
    u ∈ comp G Z x := by
  intro y hy u hyu hu
  obtain ⟨p, hp⟩ := (mem_comp G).1 hy
  refine (mem_comp G).2 ⟨p.concat hyu, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_concat, List.mem_append,
    List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hp v hv
  · exact hu

lemma comp_rel {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : x ∈ comp G Z y := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  exact (mem_comp G).2 ⟨p.reverse, by simpa using hp⟩

lemma comp_trans {Z : Finset V} {x y u : V} (h : y ∈ comp G Z x) (h2 : u ∈ comp G Z y) :
    u ∈ comp G Z x := by
  obtain ⟨p, hp⟩ := (mem_comp G).1 h
  obtain ⟨q, hq⟩ := (mem_comp G).1 h2
  refine (mem_comp G).2 ⟨p.append q, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

lemma comp_eq {Z : Finset V} {x y : V} (h : y ∈ comp G Z x) : comp G Z y = comp G Z x := by
  ext u; constructor
  · intro hu; exact comp_trans G h hu
  · intro hu; exact comp_trans G (comp_rel G h) hu

lemma comp_disj {Z : Finset V} {x y : V} (h : comp G Z x ≠ comp G Z y) :
    Disjoint (comp G Z x) (comp G Z y) := by
  rw [Finset.disjoint_left]
  intro u hx hy
  exact h ((comp_eq G hx).symm.trans (comp_eq G hy))

lemma comp_cs {Z : Finset V} {x : V} (hx : x ∉ Z) : CS G (comp G Z x) := by
  refine ⟨⟨x, self_mem_comp G hx⟩, ?_⟩
  have key : ∀ y ∈ comp G Z x, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ comp G Z x := by
    intro y hy
    obtain ⟨p, hp⟩ := (mem_comp G).1 hy
    exact ⟨p, stay_in G Z (comp G Z x) (comp_closed G) p (self_mem_comp G hx) hp⟩
  intro a ha b hb
  obtain ⟨p, hp⟩ := key a ha
  obtain ⟨q, hq⟩ := key b hb
  refine ⟨p.reverse.append q, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

lemma subset_comp {Z S : Finset V} (hS : CS G S) (hSZ : Disjoint S Z) {x : V} (hx : x ∈ S) :
    S ⊆ comp G Z x := by
  intro y hy
  obtain ⟨p, hp⟩ := hS.2 x hx y hy
  exact (mem_comp G).2 ⟨p, fun u hu => Finset.disjoint_left.1 hSZ (hp u hu)⟩

lemma comp_mono {Z Z' : Finset V} (h : Z ⊆ Z') {x : V} : comp G Z' x ⊆ comp G Z x := by
  intro y hy
  obtain ⟨p, hp⟩ := (mem_comp G).1 hy
  exact (mem_comp G).2 ⟨p, fun u hu hu' => hp u hu (h hu')⟩

lemma comp_eq_cc (v : V) (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent)
    (x : ({v}ᶜ : Set V)) (hx : x ∈ C.supp) :
    (Subtype.val '' C.supp : Set V) = ↑(comp G {v} x.val) := by
  ext y
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hx
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hx.trans ha.symm)
    obtain ⟨q, hq⟩ := map_walk_eq G _ p
    refine (mem_comp G).2 ⟨q, ?_⟩
    intro u hu
    rw [hq] at hu
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
    have := c.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at this
    simpa using this
  · intro hy
    obtain ⟨p, hp⟩ := (mem_comp G).1 hy
    have h' : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set V) := fun z hz => by simpa using hp z hz
    refine ⟨⟨y, h' y p.end_mem_support⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx]
    exact (SimpleGraph.ConnectedComponent.sound (lift_reach G _ p h')).symm

lemma noncut (Z : Finset V) (hZ : CS G Z) (h2 : 2 ≤ Z.card) : ∃ z ∈ Z, CS G (Z.erase z) := by
  have hc := (cs_iff G Z).1 hZ
  have : Nontrivial (Z : Set V) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨z, hz⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨z.1, z.2, ?_⟩
  obtain ⟨⟨z0, hz0⟩⟩ := hz.nonempty
  refine ⟨⟨z0.1, Finset.mem_erase.2 ⟨fun h => hz0 (Subtype.ext h), z0.2⟩⟩, ?_⟩
  intro x hx y hy
  rw [Finset.mem_erase] at hx hy
  have hx' : (⟨x, hx.2⟩ : (Z : Set V)) ∈ ({z}ᶜ : Set (Z : Set V)) := fun h => hx.1 (congrArg Subtype.val h)
  have hy' : (⟨y, hy.2⟩ : (Z : Set V)) ∈ ({z}ᶜ : Set (Z : Set V)) := fun h => hy.1 (congrArg Subtype.val h)
  obtain ⟨p⟩ := hz.preconnected ⟨_, hx'⟩ ⟨_, hy'⟩
  obtain ⟨q, hq⟩ := map_walk_eq (G.induce (Z : Set V)) _ p
  obtain ⟨r, hr⟩ := map_walk_eq G _ q
  refine ⟨r, ?_⟩
  intro u hu
  rw [hr, hq, List.map_map, List.mem_map] at hu
  obtain ⟨c, _, rfl⟩ := hu
  refine Finset.mem_erase.2 ⟨?_, c.1.2⟩
  intro h
  exact c.2 (Subtype.ext h)


lemma core_step (hG : G.Connected) (w : V → ℕ) (k : ℕ) (hT : 3 * k ≤ (∑ x, w x) + 2)
    (Z : Finset V) (z : V) (hzZ : z ∈ Z) (hZ' : CS G (Z.erase z))
    (hlight : ∀ x ∉ Z, ∑ y ∈ comp G Z x, w y < k)
    (hK : k ≤ ∑ y ∈ comp G (Z.erase z) z, w y)
    (hnotz : ∃ x, x ≠ z ∧ k ≤ ∑ y ∈ comp G {z} x, w y) :
    ∃ V1 V2 : Finset V, Disjoint V1 V2 ∧ CS G V1 ∧ CS G V2 ∧
      k ≤ ∑ y ∈ V1, w y ∧ k ≤ ∑ y ∈ V2, w y := by
  set Z' := Z.erase z with hZ'def
  set F : Finset (Finset V) := (Finset.univ.filter (fun u => u ∉ Z ∧ G.Adj z u)).image (comp G Z)
    with hFdef
  have memF : ∀ D ∈ F, ∃ u, u ∉ Z ∧ G.Adj z u ∧ D = comp G Z u := by
    intro D hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, hu.1, hu.2, rfl⟩
  have Fmem : ∀ u, u ∉ Z → G.Adj z u → comp G Z u ∈ F := by
    intro u hu hzu
    exact Finset.mem_image.2 ⟨u, by simp [hu, hzu], rfl⟩
  have Fdisj : ∀ D ∈ F, ∀ D' ∈ F, D ≠ D' → Disjoint D D' := by
    intro D hD D' hD' hne
    obtain ⟨u, -, -, rfl⟩ := memF D hD
    obtain ⟨u', -, -, rfl⟩ := memF D' hD'
    exact comp_disj G hne
  have Fnz : ∀ D ∈ F, ∀ a ∈ D, a ∉ Z := by
    intro D hD a ha
    obtain ⟨u, -, -, rfl⟩ := memF D hD
    exact not_mem_of_comp G ha
  have Flight : ∀ D ∈ F, ∑ y ∈ D, w y < k := by
    intro D hD
    obtain ⟨u, hu, -, rfl⟩ := memF D hD
    exact hlight u hu
  let isA1 : Finset V → Prop := fun D => ∀ a ∈ D, ∀ b ∈ Z, G.Adj a b → b = z
  set A1 := F.filter isA1 with hA1def
  let V1 : Finset (Finset V) → Finset V := fun S => insert z (S.biUnion id)
  have V1w : ∀ S ⊆ F, ∑ y ∈ V1 S, w y = w z + ∑ D ∈ S, ∑ y ∈ D, w y := by
    intro S hS
    have hz : z ∉ S.biUnion id := by
      intro h
      obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.1 h
      exact Fnz D (hS hD) z hzD hzZ
    simp only [V1]
    rw [Finset.sum_insert hz, Finset.sum_biUnion]
    · rfl
    · intro D hD D' hD' hne
      exact Fdisj D (hS hD) D' (hS hD') hne
  -- choose minimal S
  set 𝒮 := F.powerset.filter (fun S => A1 ⊆ S ∧ k ≤ ∑ y ∈ V1 S, w y) with h𝒮
  have hF𝒮 : F ∈ 𝒮 := by
    rw [h𝒮, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨subset_rfl, Finset.filter_subset _ _, le_trans hK (Finset.sum_le_sum_of_subset ?_)⟩
    have hcl : ∀ x ∈ V1 F, ∀ y, G.Adj x y → y ∉ Z' → y ∈ V1 F := by
      intro x hx u hxu hu
      by_cases huz : u = z
      · subst huz; exact Finset.mem_insert_self _ _
      have huZ : u ∉ Z := fun h => hu (Finset.mem_erase.2 ⟨huz, h⟩)
      simp only [V1, Finset.mem_insert, Finset.mem_biUnion, id] at hx ⊢
      right
      rcases hx with rfl | ⟨D, hD, hxD⟩
      · exact ⟨comp G Z u, Fmem u huZ hxu, self_mem_comp G huZ⟩
      · obtain ⟨u0, -, -, rfl⟩ := memF D hD
        exact ⟨comp G Z u0, hD, comp_closed G x hxD u hxu huZ⟩
    intro y hy
    obtain ⟨p, hp⟩ := (mem_comp G).1 hy
    exact stay_in G Z' (V1 F) hcl p (Finset.mem_insert_self _ _) hp y p.end_mem_support
  obtain ⟨S, hS𝒮, hSmin⟩ := Finset.exists_min_image 𝒮 Finset.card ⟨F, hF𝒮⟩
  rw [h𝒮, Finset.mem_filter, Finset.mem_powerset] at hS𝒮
  obtain ⟨hSF, hA1S, hSw⟩ := hS𝒮
  have zV1 : z ∈ V1 S := Finset.mem_insert_self _ _
  have memV1 : ∀ x ∈ V1 S, x ≠ z → ∃ D ∈ S, x ∈ D := by
    intro x hx hxz
    simp only [V1, Finset.mem_insert, Finset.mem_biUnion, id] at hx
    rcases hx with h | h
    · exact absurd h hxz
    · exact h
  set V2 := Finset.univ \ V1 S with hV2
  have memV2 : ∀ x, x ∈ V2 ↔ x ∉ V1 S := by intro x; simp [hV2]
  -- V1 connected
  have hV1cs : CS G (V1 S) := by
    have hz1 : CS G {z} := ⟨⟨z, Finset.mem_singleton_self _⟩, by
      intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy
      exact ⟨.nil, by simp⟩⟩
    have := cs_star G {z} hz1 S (by
      intro D hD
      obtain ⟨u, hu, hzu, rfl⟩ := memF D (hSF hD)
      exact ⟨comp_cs G hu, u, self_mem_comp G hu, z, Finset.mem_singleton_self _, hzu.symm⟩)
    show CS G (insert z (S.biUnion id))
    rw [Finset.insert_eq]
    exact this
  -- V2 connected
  have notZ : ∀ y ∈ V2, y ∉ Z' → y ∉ Z := by
    intro y hy hyZ' hyZ
    have : y ≠ z := fun h => (memV2 y).1 hy (h ▸ zV1)
    exact hyZ' (Finset.mem_erase.2 ⟨this, hyZ⟩)
  have compV2 : ∀ y ∈ V2, y ∉ Z → comp G Z y ⊆ V2 := by
    intro y hy hyZ u hu
    rw [memV2]
    intro huV1
    have huz : u ≠ z := fun h => not_mem_of_comp G hu (h ▸ hzZ)
    obtain ⟨D, hD, huD⟩ := memV1 u huV1 huz
    obtain ⟨u0, -, -, rfl⟩ := memF D (hSF hD)
    have : y ∈ comp G Z u0 := comp_trans G huD (comp_rel G hu)
    apply (memV2 y).1 hy
    simp only [V1, Finset.mem_insert, Finset.mem_biUnion, id]
    exact Or.inr ⟨_, hD, this⟩
  have Z'V2 : Z' ⊆ V2 := by
    intro b hb
    rw [memV2]
    intro hbV1
    obtain ⟨hbz, hbZ⟩ := Finset.mem_erase.1 hb
    obtain ⟨D, hD, hbD⟩ := memV1 b hbV1 hbz
    exact Fnz D (hSF hD) b hbD hbZ
  have edgeZ' : ∀ y ∈ V2, y ∉ Z → ∃ a ∈ comp G Z y, ∃ b ∈ Z', G.Adj a b := by
    intro y hy hyZ
    by_contra hno
    push Not at hno
    obtain ⟨p⟩ := hG.preconnected y z
    obtain ⟨a, b, hab, ha, hb, -, -⟩ := exit_edge G (comp G Z y) p (self_mem_comp G hyZ)
      (fun h => not_mem_of_comp G h hzZ)
    have hbZ : b ∈ Z := by
      by_contra hbZ
      exact hb (comp_closed G a ha b hab hbZ)
    have hbz : b = z := by
      by_contra hbz
      exact hno a ha b (Finset.mem_erase.2 ⟨hbz, hbZ⟩) hab
    subst hbz
    have haZ : a ∉ Z := not_mem_of_comp G ha
    have hDF : comp G Z y ∈ F := by
      rw [← comp_eq G ha]
      exact Fmem a haZ hab.symm
    have hA1 : comp G Z y ∈ A1 := by
      rw [hA1def, Finset.mem_filter]
      refine ⟨hDF, ?_⟩
      intro a' ha' b' hb' hab'
      by_contra hne
      exact hno a' ha' b' (Finset.mem_erase.2 ⟨hne, hb'⟩) hab'
    apply (memV2 y).1 hy
    simp only [V1, Finset.mem_insert, Finset.mem_biUnion, id]
    exact Or.inr ⟨_, hA1S hA1, self_mem_comp G hyZ⟩
  have hV2cs : CS G V2 := by
    have heq : V2 = Z' ∪ ((V2 \ Z').image (comp G Z)).biUnion id := by
      ext y
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, id]
      constructor
      · intro hy
        by_cases hyZ' : y ∈ Z'
        · exact Or.inl hyZ'
        · exact Or.inr ⟨comp G Z y, ⟨y, ⟨hy, hyZ'⟩, rfl⟩,
            self_mem_comp G (notZ y hy hyZ')⟩
      · rintro (h | ⟨D, ⟨y', ⟨hy', hy'Z'⟩, rfl⟩, hyD⟩)
        · exact Z'V2 h
        · exact compV2 y' hy' (notZ y' hy' hy'Z') hyD
    rw [heq]
    refine cs_star G Z' hZ' _ ?_
    intro D hD
    obtain ⟨y', hy'm, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨hy', hy'Z'⟩ := Finset.mem_sdiff.1 hy'm
    have hy'Z := notZ y' hy' hy'Z'
    exact ⟨comp_cs G hy'Z, edgeZ' y' hy' hy'Z⟩
  have hsplit : ∑ y ∈ V2, w y + ∑ y ∈ V1 S, w y = ∑ y, w y :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hV2w : k ≤ ∑ y ∈ V2, w y := by
    by_cases hC : ∃ C ∈ S, C ∉ A1
    · obtain ⟨C, hCS, hCA⟩ := hC
      have hlt : (S.erase C).card < S.card := Finset.card_erase_lt_of_mem hCS
      have hnot : S.erase C ∉ 𝒮 := fun h => absurd (hSmin _ h) (by omega)
      have hsub : S.erase C ⊆ F := (Finset.erase_subset _ _).trans hSF
      have hA1' : A1 ⊆ S.erase C := by
        intro D hD
        exact Finset.mem_erase.2 ⟨fun h => hCA (h ▸ hD), hA1S hD⟩
      have hw' : ∑ y ∈ V1 (S.erase C), w y < k := by
        by_contra hge
        exact hnot (by
          rw [h𝒮, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hsub, hA1', by omega⟩)
      rw [V1w _ hsub] at hw'
      rw [V1w _ hSF] at hSw
      have hsum := Finset.sum_erase_add S (fun D => ∑ y ∈ D, w y) hCS
      have hCl := Flight C (hSF hCS)
      have h1 : ∑ y ∈ V1 S, w y = w z + ∑ D ∈ S, ∑ y ∈ D, w y := V1w _ hSF
      omega
    · push Not at hC
      obtain ⟨x, hxz, hxk⟩ := hnotz
      by_cases hxV1 : x ∈ V1 S
      · exfalso
        obtain ⟨D, hD, hxD⟩ := memV1 x hxV1 hxz
        have hDA : D ∈ A1 := hC D hD
        rw [hA1def, Finset.mem_filter] at hDA
        have hcl : ∀ a ∈ D, ∀ u, G.Adj a u → u ∉ ({z} : Finset V) → u ∈ D := by
          intro a ha u hau hu
          rw [Finset.mem_singleton] at hu
          have huZ : u ∉ Z := fun h => hu (hDA.2 a ha u h hau)
          obtain ⟨u0, -, -, rfl⟩ := memF D (hSF hD)
          exact comp_closed G a ha u hau huZ
        have hsub : comp G {z} x ⊆ D := by
          intro y hy
          obtain ⟨p, hp⟩ := (mem_comp G).1 hy
          exact stay_in G {z} D hcl p hxD hp y p.end_mem_support
        have := Finset.sum_le_sum_of_subset (f := w) hsub
        have := Flight D (hSF hD)
        omega
      · have hcl : ∀ a ∈ V2, ∀ u, G.Adj a u → u ∉ ({z} : Finset V) → u ∈ V2 := by
          intro a ha u hau hu
          rw [Finset.mem_singleton] at hu
          rw [memV2]
          intro huV1
          obtain ⟨D, hD, huD⟩ := memV1 u huV1 hu
          have hDA : D ∈ A1 := hC D hD
          rw [hA1def, Finset.mem_filter] at hDA
          have haz : a ≠ z := fun h => (memV2 a).1 ha (h ▸ zV1)
          have haZ : a ∉ Z := fun h => haz (hDA.2 u huD a h hau.symm)
          obtain ⟨u0, -, -, rfl⟩ := memF D (hSF hD)
          apply (memV2 a).1 ha
          simp only [V1, Finset.mem_insert, Finset.mem_biUnion, id]
          exact Or.inr ⟨_, hD, comp_closed G u huD a hau.symm haZ⟩
        have hsub : comp G {z} x ⊆ V2 := by
          intro y hy
          obtain ⟨p, hp⟩ := (mem_comp G).1 hy
          exact stay_in G {z} V2 hcl p ((memV2 x).2 hxV1) hp y p.end_mem_support
        exact le_trans hxk (Finset.sum_le_sum_of_subset hsub)
  refine ⟨V1 S, V2, ?_, hV1cs, hV2cs, hSw, hV2w⟩
  rw [hV2]
  exact Finset.disjoint_sdiff


lemma exists_two (hG : G.Connected) (w : V → ℕ) (k : ℕ) (hT : 3 * k ≤ (∑ x, w x) + 2)
    (hnot : ∀ v, ∃ x, x ≠ v ∧ k ≤ ∑ y ∈ comp G {v} x, w y) :
    ∃ V1 V2 : Finset V, Disjoint V1 V2 ∧ CS G V1 ∧ CS G V2 ∧
      k ≤ ∑ y ∈ V1, w y ∧ k ≤ ∑ y ∈ V2, w y := by
  set 𝒵 := Finset.univ.powerset.filter
    (fun Z : Finset V => CS G Z ∧ ∀ x ∉ Z, ∑ y ∈ comp G Z x, w y < k) with h𝒵
  have huniv : (Finset.univ : Finset V) ∈ 𝒵 := by
    rw [h𝒵, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨v⟩ := hG.nonempty
    refine ⟨subset_rfl, ⟨⟨v, Finset.mem_univ _⟩, fun x _ y _ =>
      ⟨(hG.preconnected x y).some, fun _ _ => Finset.mem_univ _⟩⟩, ?_⟩
    intro x hx
    exact absurd (Finset.mem_univ x) hx
  obtain ⟨Z, hZ𝒵, hmin⟩ := Finset.exists_min_image 𝒵 Finset.card ⟨_, huniv⟩
  have hZ := hZ𝒵
  rw [h𝒵, Finset.mem_filter] at hZ
  obtain ⟨-, hZcs, hZl⟩ := hZ
  have h2 : 2 ≤ Z.card := by
    by_contra hlt
    have hpos : 0 < Z.card := Finset.card_pos.2 hZcs.1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by omega : Z.card = 1)
    obtain ⟨x, hxv, hxk⟩ := hnot v
    have := hZl x (by simpa using hxv)
    omega
  obtain ⟨z, hzZ, hZ'⟩ := noncut G Z hZcs h2
  have hnl : ¬ ∀ x ∉ Z.erase z, ∑ y ∈ comp G (Z.erase z) x, w y < k := by
    intro hl
    have hmem : Z.erase z ∈ 𝒵 := by
      rw [h𝒵, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, hZ', hl⟩
    have := hmin _ hmem
    have := Finset.card_erase_lt_of_mem hzZ
    omega
  push Not at hnl
  obtain ⟨x0, hx0, hx0k⟩ := hnl
  have hz0 : z ∈ comp G (Z.erase z) x0 := by
    by_contra hz
    have hav : ∀ y ∈ comp G (Z.erase z) x0, y ∉ Z := by
      intro y hy hyZ
      have hyz : y ≠ z := fun h => hz (h ▸ hy)
      exact not_mem_of_comp G hy (Finset.mem_erase.2 ⟨hyz, hyZ⟩)
    have hself := self_mem_comp G hx0
    have hsub : comp G (Z.erase z) x0 ⊆ comp G Z x0 :=
      subset_comp G (comp_cs G hx0) (Finset.disjoint_left.2 hav) hself
    have := Finset.sum_le_sum_of_subset (f := w) hsub
    have := hZl x0 (hav x0 hself)
    omega
  have hK : k ≤ ∑ y ∈ comp G (Z.erase z) z, w y := by
    rw [comp_eq G hz0]; exact hx0k
  exact core_step G hG w k hT Z z hzZ hZ' hZl hK (hnot z)

lemma key1 (w : V → ℕ) (k : ℕ) (v : V) :
    (∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ∑ᶠ x ∈ Subtype.val '' C.supp, w x < k) ↔
      ∀ x, x ≠ v → ∑ y ∈ comp G {v} x, w y < k := by
  constructor
  · intro h x hx
    have hx' : x ∈ ({v}ᶜ : Set V) := hx
    have := h ((G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx'⟩)
    rwa [comp_eq_cc G v _ ⟨x, hx'⟩ SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
      finsum_mem_coe_finset] at this
  · intro h C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      rw [comp_eq_cc G v _ x SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
        finsum_mem_coe_finset]
      exact h x.1 x.2

lemma heavy_of_set (w : V → ℕ) (k : ℕ) (v : V) (U : Set V) (hU : (G.induce U).Connected)
    (hv : v ∉ U) (hk : k ≤ ∑ᶠ x ∈ U, w x) : ∃ x, x ≠ v ∧ k ≤ ∑ y ∈ comp G {v} x, w y := by
  obtain ⟨⟨u, hu⟩⟩ := hU.nonempty
  have hcs : CS G U.toFinset := by
    rw [cs_iff, Set.coe_toFinset]; exact hU
  have hsub : U.toFinset ⊆ comp G {v} u :=
    subset_comp G hcs (Finset.disjoint_singleton_right.2 (by simpa using hv))
      (by simpa using hu)
  refine ⟨u, fun h => hv (h ▸ hu), ?_⟩
  rw [finsum_mem_eq_toFinset_sum] at hk
  exact le_trans hk (Finset.sum_le_sum_of_subset hsub)

end comp
end GM5_THC

open GM5_THC in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (w : V → ℕ) (k : ℕ) (hk : 0 < k) (hkw : 3 * k ≤ (∑ x, w x) + 2) :
    Xor
      (∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ (G.induce V₁).Connected ∧ (G.induce V₂).Connected ∧
        k ≤ ∑ᶠ x ∈ V₁, w x ∧ k ≤ ∑ᶠ x ∈ V₂, w x)
      (∃ v : V, ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ∑ᶠ x ∈ Subtype.val '' C.supp, w x < k) := by
  classical
  have notboth : (∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ (G.induce V₁).Connected ∧
      (G.induce V₂).Connected ∧ k ≤ ∑ᶠ x ∈ V₁, w x ∧ k ≤ ∑ᶠ x ∈ V₂, w x) →
      (∃ v : V, ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ∑ᶠ x ∈ Subtype.val '' C.supp, w x < k) → False := by
    rintro ⟨V₁, V₂, hd, h1, h2, hw1, hw2⟩ ⟨v, hv⟩
    rw [key1] at hv
    by_cases hv1 : v ∈ V₁
    · have hv2 : v ∉ V₂ := Set.disjoint_left.1 hd hv1
      obtain ⟨x, hxv, hxk⟩ := heavy_of_set G w k v V₂ h2 hv2 hw2
      exact absurd (hv x hxv) (by omega)
    · obtain ⟨x, hxv, hxk⟩ := heavy_of_set G w k v V₁ h1 hv1 hw1
      exact absurd (hv x hxv) (by omega)
  by_cases hb : ∃ v : V, ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
      ∑ᶠ x ∈ Subtype.val '' C.supp, w x < k
  · exact Or.inr ⟨hb, fun ha => notboth ha hb⟩
  · have hnot : ∀ v, ∃ x, x ≠ v ∧ k ≤ ∑ y ∈ comp G {v} x, w y := by
      intro v
      have := fun h => hb ⟨v, h⟩
      rw [key1] at this
      by_contra hne
      push Not at hne
      exact this hne
    obtain ⟨V1, V2, hd, h1, h2, hw1, hw2⟩ := exists_two G hG w k hkw hnot
    refine Or.inl ⟨⟨(V1 : Set V), (V2 : Set V), Finset.disjoint_coe.2 hd,
      (cs_iff G V1).1 h1, (cs_iff G V2).1 h2, ?_, ?_⟩, hb⟩
    · rw [finsum_mem_coe_finset]; exact hw1
    · rw [finsum_mem_coe_finset]; exact hw2
