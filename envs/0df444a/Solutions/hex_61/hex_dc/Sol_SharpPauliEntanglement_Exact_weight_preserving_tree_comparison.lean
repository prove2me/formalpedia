-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.weight_preserving_tree_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.316639+00:00
-- url     : https://prove2.me/submissions/004767f2-ba81-4a6e-9ed9-6fc7b5236680

import Definitions.hex_0f.hex_dd.Def_SharpPauliEntanglement_Exact_PathTree
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TN36
open SharpPauliEntanglement.Exact
section Comp
variable {V : Type}
def RelIn (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop := a ∈ C ∧ b ∈ C ∧ G.Adj a b
theorem relIn_symm (G : SimpleGraph V) (C : Finset V) {a b : V} (h : RelIn G C a b) :
    RelIn G C b a := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem rtg_symm (G : SimpleGraph V) (C : Finset V) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G C) b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (relIn_symm G C hbc) ih
theorem rtg_mono (G : SimpleGraph V) {C D : Finset V} (hCD : C ⊆ D) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G D) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hCD h.1, hCD h.2.1, h.2.2⟩) _ _ h
theorem preconnected_iff (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).Preconnected ↔
      ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  constructor
  · intro h v hv w hw
    have hr := h ⟨v, hv⟩ ⟨w, hw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (fun x : (C : Set V) => (x : V))
      (p := RelIn G C) (fun a b hab => ⟨a.2, b.2, by simpa using hab⟩) _ _ hr
    simpa using this
  · intro h x y
    have hr := h x.1 x.2 y.1 y.2
    have key : ∀ w, Relation.ReflTransGen (RelIn G C) x.1 w → ∀ hw : w ∈ C,
        (G.induce (C : Set V)).Reachable x ⟨w, hw⟩ := by
      intro w hxw
      induction hxw with
      | refl => intro hw; exact SimpleGraph.Reachable.refl _
      | tail _ hbc ih =>
        intro hw
        refine (ih hbc.1).trans ?_
        exact SimpleGraph.Adj.reachable (by simpa using hbc.2.2)
    exact key y.1 hr y.2
theorem mem_components_iff (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) :
    C ∈ components G U ↔ C ⊆ U ∧ C.Nonempty ∧
      (∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w) ∧
      (∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C) := by
  unfold components ConnectedSet
  simp only [Finset.mem_filter, Finset.mem_powerset, preconnected_iff]
  tauto
def compOf (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => Relation.ReflTransGen (RelIn G U) v w)
theorem rtg_in_comp (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (w : V)
    (h : Relation.ReflTransGen (RelIn G U) v w) (hv : v ∈ U) :
    Relation.ReflTransGen (RelIn G (compOf G U v)) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hvb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_, hbc.2.2⟩
    · exact Finset.mem_filter.2 ⟨hbc.1, hvb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1, hvb.tail hbc⟩
theorem compOf_mem (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (hv : v ∈ U) :
    compOf G U v ∈ components G U := by
  rw [mem_components_iff]
  refine ⟨Finset.filter_subset _ _, ⟨v, Finset.mem_filter.2 ⟨hv, .refl⟩⟩, ?_, ?_⟩
  · intro a ha b hb
    have ha' := rtg_in_comp G U v a (Finset.mem_filter.1 ha).2 hv
    have hb' := rtg_in_comp G U v b (Finset.mem_filter.1 hb).2 hv
    exact (rtg_symm G _ ha').trans hb'
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hj, hi'.2.tail ⟨hi'.1, hj, hij⟩⟩
theorem eq_compOf (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) (hC : C ∈ components G U)
    (v : V) (hv : v ∈ C) : C = compOf G U v := by
  rw [mem_components_iff] at hC
  obtain ⟨hCU, -, hconn, hclosed⟩ := hC
  ext w
  constructor
  · intro hw
    exact Finset.mem_filter.2 ⟨hCU hw, rtg_mono G hCU (hconn v hv w hw)⟩
  · intro hw
    have key : ∀ x, Relation.ReflTransGen (RelIn G U) v x → x ∈ C := by
      intro x hx
      induction hx with
      | refl => exact hv
      | tail _ hbc ih => exact hclosed _ ih _ hbc.2.1 hbc.2.2
    exact key w (Finset.mem_filter.1 hw).2
theorem comp_eq_of_mem (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (v : V) (hvC : v ∈ C) (hvD : v ∈ D) :
    C = D := by
  rw [eq_compOf G U C hC v hvC, eq_compOf G U D hD v hvD]
theorem comp_subset (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C ⊆ U := ((mem_components_iff G U C).1 hC).1
theorem comp_nonempty (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := ((mem_components_iff G U C).1 hC).2.1
theorem biUnion_components (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    (components G U).biUnion id = U := by
  ext v
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨C, hC, hv⟩; exact comp_subset G hC hv
  · intro hv
    exact ⟨compOf G U v, compOf_mem G U v hv, Finset.mem_filter.2 ⟨hv, .refl⟩⟩
theorem components_pairwiseDisjoint (G : SimpleGraph V) [DecidableEq V] (U : Finset V) :
    ((components G U : Set (Finset V))).PairwiseDisjoint id := by
  intro C hC D hD hne
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro v hvC hvD
  exact hne (comp_eq_of_mem G U C D hC hD v hvC hvD)
theorem connectedSet_iff (G : SimpleGraph V) (C : Finset V) :
    ConnectedSet G C ↔ C.Nonempty ∧ ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  unfold ConnectedSet; rw [preconnected_iff]
end Comp
section Paths
variable {m : ℕ} (G A : SimpleGraph (Fin m)) (v : Fin m)
theorem mem_SP (p : List (Fin m)) :
    p ∈ simplePaths G v ↔ p.Nodup ∧ p.head? = some v ∧ p.IsChain G.Adj := by
  unfold simplePaths
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨p.length, ?_, p.get, List.ofFn_get p⟩, h1, h2, h3⟩
    have := h1.length_le_card
    simp only [Fintype.card_fin] at this ⊢
    omega
theorem ne_nil_of_SP {p : List (Fin m)} (hp : p ∈ simplePaths G v) : p ≠ [] := by
  intro h; subst h; simp [mem_SP] at hp
theorem endp_eq_getLast {p : List (Fin m)} (hp : p ≠ []) :
    pathEndpoint v p = p.getLast hp := by
  unfold pathEndpoint
  rw [List.getLast?_eq_some_getLast hp]
  rfl
theorem endp_snoc (p : List (Fin m)) (x : Fin m) : pathEndpoint v (p ++ [x]) = x := by
  unfold pathEndpoint
  simp
theorem snoc_mem_SP {p : List (Fin m)} (hp : p ∈ simplePaths G v) {x : Fin m} (hx : x ∉ p)
    (hadj : G.Adj (pathEndpoint v p) x) : p ++ [x] ∈ simplePaths G v := by
  have hne := ne_nil_of_SP G v hp
  rw [mem_SP] at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hx ha
  · rw [List.head?_append_of_ne_nil _ hne]; exact h2
  · refine h3.append (List.isChain_singleton x) ?_
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
    simp only [List.head?_cons, Option.mem_some_iff] at hb
    subst ha hb
    rw [← endp_eq_getLast v hne]
    exact hadj
theorem dropLast_snoc_endp {p : List (Fin m)} (hp : p ≠ []) :
    p = p.dropLast ++ [pathEndpoint v p] := by
  rw [endp_eq_getLast v hp, List.dropLast_append_getLast hp]
theorem dropLast_ne_nil_of_SP {p : List (Fin m)} (hp : p ∈ simplePaths G v) (hpv : p ≠ [v]) :
    p.dropLast ≠ [] := by
  have hne := ne_nil_of_SP G v hp
  rw [mem_SP] at hp
  intro h
  have := dropLast_snoc_endp v hne
  rw [h, List.nil_append] at this
  apply hpv
  rw [this] at hp ⊢
  simp only [List.head?_cons, Option.some.injEq] at hp
  rw [hp.2.1]
theorem dropLast_mem_SP {p : List (Fin m)} (hp : p ∈ simplePaths G v) (hpv : p ≠ [v]) :
    p.dropLast ∈ simplePaths G v := by
  have hne := ne_nil_of_SP G v hp
  have hdne := dropLast_ne_nil_of_SP G v hp hpv
  have hsplit := dropLast_snoc_endp v hne
  rw [mem_SP] at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1.sublist (List.dropLast_sublist p), ?_, h3.dropLast⟩
  rw [hsplit, List.head?_append_of_ne_nil _ hdne] at h2
  exact h2
theorem adj_endp_dropLast {p : List (Fin m)} (hp : p ∈ simplePaths G v) (hpv : p ≠ [v]) :
    G.Adj (pathEndpoint v p.dropLast) (pathEndpoint v p) := by
  have hne := ne_nil_of_SP G v hp
  have hdne := dropLast_ne_nil_of_SP G v hp hpv
  rw [mem_SP] at hp
  have := hp.2.2.rel_getLast_dropLast hdne
  rw [endp_eq_getLast v hne, endp_eq_getLast v hdne]
  exact this
theorem isPathChild_iff (p q : List (Fin m)) : IsPathChild v p q ↔ ∃ x, q = p ++ [x] := by
  unfold IsPathChild
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨x, rfl⟩; rw [endp_snoc]
theorem pathTree_adj_dropLast {p : List (Fin m)} (hp : p ∈ simplePaths G v) (hpv : p ≠ [v]) :
    (pathTree G v).Adj p.dropLast p := by
  have hne := ne_nil_of_SP G v hp
  refine ⟨dropLast_mem_SP G v hp hpv, hp, ?_, Or.inl ?_⟩
  · intro h
    have := congrArg List.length h
    have h2 := congrArg List.length (dropLast_snoc_endp v hne)
    simp only [List.length_append, List.length_singleton] at h2
    omega
  · rw [isPathChild_iff]; exact ⟨_, dropLast_snoc_endp v hne⟩
theorem pathTree_adj_iff (p q : List (Fin m)) :
    (pathTree G v).Adj p q ↔ p ∈ simplePaths G v ∧ q ∈ simplePaths G v ∧
      ((∃ x, q = p ++ [x]) ∨ (∃ x, p = q ++ [x])) := by
  unfold pathTree
  simp only [isPathChild_iff]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    rintro rfl
    rcases h4 with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    · have := congrArg List.length hx
      simp at this
end Paths
section Struct
variable {m : ℕ} (G A : SimpleGraph (Fin m)) (v : Fin m)
theorem root_mem_SP : [v] ∈ simplePaths G v := by
  rw [mem_SP]; simp
theorem endp_root : pathEndpoint v [v] = v := by simp [pathEndpoint]
theorem snoc_mem_SP_iff {p : List (Fin m)} (hp : p ∈ simplePaths G v) (x : Fin m) :
    p ++ [x] ∈ simplePaths G v ↔ x ∉ p ∧ G.Adj (pathEndpoint v p) x := by
  constructor
  · intro h
    have hne := ne_nil_of_SP G v hp
    rw [mem_SP] at h
    obtain ⟨h1, -, h3⟩ := h
    refine ⟨?_, ?_⟩
    · intro hx
      rw [List.nodup_append] at h1
      exact h1.2.2 x hx x (List.mem_singleton_self x) rfl
    · rw [List.isChain_append] at h3
      have := h3.2.2 (p.getLast hne) (by rw [List.getLast?_eq_some_getLast hne]; rfl) x (by simp)
      rw [endp_eq_getLast v hne]; exact this
  · rintro ⟨h1, h2⟩; exact snoc_mem_SP G v hp h1 h2
theorem pathChildren_eq {p : List (Fin m)} (hp : p ∈ simplePaths G v) :
    pathChildren G v p = (Finset.univ.filter (fun x => x ∉ p ∧ G.Adj (pathEndpoint v p) x)).image
      (fun x => p ++ [x]) := by
  ext q
  unfold pathChildren
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, isPathChild_iff]
  constructor
  · rintro ⟨hq, x, rfl⟩
    exact ⟨x, (snoc_mem_SP_iff G v hp x).1 hq, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(snoc_mem_SP_iff G v hp x).2 hx, x, rfl⟩
theorem card_pathChildren {p : List (Fin m)} (hp : p ∈ simplePaths G v) :
    (pathChildren G v p).card =
      (Finset.univ.filter (fun x => x ∉ p ∧ G.Adj (pathEndpoint v p) x)).card := by
  rw [pathChildren_eq G v hp]
  apply Finset.card_image_of_injective
  intro x y h
  simpa using h
theorem root_children : (pathChildren G v [v]).card = degree G v := by
  rw [card_pathChildren G v (root_mem_SP G v), endp_root]
  unfold degree
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨fun hx => G.loopless.irrefl v (hx ▸ h), h⟩
theorem children_le (Δ : ℕ) (hD : DegreeBound G Δ) (p : List (Fin m))
    (hp : p ∈ simplePaths G v) (hpv : p ≠ [v]) : (pathChildren G v p).card ≤ Δ - 1 := by
  rw [card_pathChildren G v hp]
  set z := pathEndpoint v p
  set y := pathEndpoint v p.dropLast
  have hyz : G.Adj z y := (adj_endp_dropLast G v hp hpv).symm
  have hyp : y ∈ p := by
    have hdne := dropLast_ne_nil_of_SP G v hp hpv
    have : y ∈ p.dropLast := by show pathEndpoint v p.dropLast ∈ _; rw [endp_eq_getLast v hdne]; exact List.getLast_mem hdne
    exact List.dropLast_subset p this
  have hsub : Finset.univ.filter (fun x => x ∉ p ∧ G.Adj z x) ⊆
      (Finset.univ.filter (G.Adj z)).erase y := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
    exact ⟨fun h => hx.1 (h ▸ hyp), hx.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 : y ∈ Finset.univ.filter (G.Adj z) := by simpa using hyz
  rw [Finset.card_erase_of_mem h2] at h1
  have h3 : (Finset.univ.filter (G.Adj z)).card ≤ Δ := by
    have := hD z
    unfold degree at this
    convert this using 2
  omega
theorem root_reach (H : SimpleGraph (List (Fin m))) (L : Finset (List (Fin m)))
    (hL : L ⊆ simplePaths G v) (hcl : ∀ p ∈ L, p ≠ [v] → p.dropLast ∈ L)
    (hH : ∀ p ∈ L, p ≠ [v] → H.Adj p.dropLast p) :
    ∀ p ∈ L, Relation.ReflTransGen (RelIn H L) [v] p := by
  have key : ∀ n, ∀ p ∈ L, p.length = n → Relation.ReflTransGen (RelIn H L) [v] p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hn
      by_cases hpv : p = [v]
      · subst hpv; exact .refl
      · have hne := ne_nil_of_SP G v (hL hp)
        have hd := hcl p hp hpv
        have hlen : p.dropLast.length < n := by
          rw [List.length_dropLast, ← hn]
          have : p.length ≠ 0 := by simpa using hne
          omega
        exact (ih _ hlen _ hd rfl).tail ⟨hd, hp, hH p hp hpv⟩
  exact fun p hp => key _ p hp rfl
theorem isTree_pathTree :
    ((pathTree G v).induce (simplePaths G v : Set (List (Fin m)))).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨[v], root_mem_SP G v⟩⟩⟩
    rw [preconnected_iff]
    have hr := root_reach G v (pathTree G v) (simplePaths G v) (subset_refl _)
      (fun p hp hpv => dropLast_mem_SP G v hp hpv)
      (fun p hp hpv => pathTree_adj_dropLast G v hp hpv)
    intro p hp q hq
    exact (rtg_symm _ _ (hr p hp)).trans (hr q hq)
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    have main : ∀ a b : (simplePaths G v : Set (List (Fin m))), (∃ x, b.1 = a.1 ++ [x]) →
        ((pathTree G v).induce (simplePaths G v : Set (List (Fin m)))).IsBridge s(a, b) := by
      intro a b ⟨x, hx⟩
      rw [SimpleGraph.isBridge_iff]
      intro hreach
      have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hreach.symm
      have inv : ∀ c, Relation.ReflTransGen
          ((pathTree G v).induce (simplePaths G v : Set (List (Fin m)))
            |>.deleteEdges {s(a, b)}).Adj b c → b.1 <+: c.1 := by
        intro c hc
        induction hc with
        | refl => exact List.prefix_refl _
        | @tail c d _ hcd ih =>
          rw [SimpleGraph.deleteEdges_adj] at hcd
          obtain ⟨hcd, hne⟩ := hcd
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hcd
          rw [pathTree_adj_iff] at hcd
          rcases hcd.2.2 with ⟨y, hy⟩ | ⟨y, hy⟩
          · rw [hy]; exact ih.trans (List.prefix_append _ _)
          · rw [hy, List.prefix_concat_iff] at ih
            rcases ih with h | h
            · exfalso
              apply hne
              have hcb : c = b := Subtype.ext (by rw [hy, h])
              have hda : d = a := by
                apply Subtype.ext
                have : d.1 ++ [y] = a.1 ++ [x] := by rw [← h, hx]
                exact List.append_inj_left' this rfl
              rw [hcb, hda, Set.mem_singleton_iff, Sym2.eq_swap]
            · exact h
      have := (inv a hr).length_le
      rw [hx] at this
      simp at this
    intro a b hab
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hab
    rw [pathTree_adj_iff] at hab
    rcases hab.2.2 with h | h
    · exact main a b h
    · rw [Sym2.eq_swap]; exact main b a h
end Struct
section Lift
variable {m : ℕ} (G A : SimpleGraph (Fin m)) (v : Fin m)
def Inv (γ T : Finset (Fin m)) (L : Finset (List (Fin m))) : Prop :=
  T ⊆ γ ∧ L ⊆ simplePaths G v ∧ [v] ∈ L ∧ (∀ p ∈ L, p ≠ [v] → p.dropLast ∈ L) ∧
  (∀ p ∈ L, ∀ y ∈ p, y ∈ T) ∧ Set.InjOn (pathEndpoint v) (L : Set (List (Fin m))) ∧
  L.image (pathEndpoint v) = T ∧
  (∀ p ∈ L, ∀ q ∈ L, Relation.ReflTransGen (RelIn A γ) (pathEndpoint v p) (pathEndpoint v q) →
    Relation.ReflTransGen (RelIn (redPathTree G A v) L) p q)
theorem inv_start (γ : Finset (Fin m)) (hv : v ∈ γ) : Inv G A v γ {v} {[v]} := by
  refine ⟨by simpa using hv, by simpa using root_mem_SP G v, Finset.mem_singleton_self _, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro p hp hpv; exact absurd (Finset.mem_singleton.1 hp) hpv
  · intro p hp y hy
    rw [Finset.mem_singleton.1 hp, List.mem_singleton] at hy
    simp [hy]
  · simp
  · simp [endp_root]
  · intro p hp q hq _
    rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
theorem crossing {α : Type} (R : α → α → Prop) (T : Finset α) {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ c d, c ∈ T ∧ d ∉ T ∧ R c d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ T
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc
theorem inv_step (γ T : Finset (Fin m)) (L : Finset (List (Fin m))) (hI : Inv G A v γ T L)
    (z w : Fin m) (hz : z ∈ T) (hw : w ∈ γ) (hwT : w ∉ T) (hzw : G.Adj z w)
    (hcase : A.Adj z w ∨ ∀ a ∈ T, ∀ b ∈ γ, b ∉ T → ¬ A.Adj a b) :
    ∃ L', Inv G A v γ (insert w T) L' := by
  obtain ⟨hTγ, hLS, hvL, hcl, hvert, hinj, himg, hred⟩ := hI
  have : z ∈ L.image (pathEndpoint v) := by rw [himg]; exact hz
  obtain ⟨pz, hpz, hpze⟩ := Finset.mem_image.1 this
  set q := pz ++ [w] with hq
  have hwpz : w ∉ pz := fun h => hwT (hvert pz hpz w h)
  have hqS : q ∈ simplePaths G v := snoc_mem_SP G v (hLS hpz) hwpz (by rw [hpze]; exact hzw)
  have hqe : pathEndpoint v q = w := endp_snoc v pz w
  have hqL : q ∉ L := by
    intro h
    apply hwT
    rw [← himg, ← hqe]
    exact Finset.mem_image_of_mem _ h
  have hqv : q ≠ [v] := by
    intro h
    have := congrArg List.length h
    simp only [hq, List.length_append, List.length_cons, List.length_nil] at this
    have : pz = [] := List.length_eq_zero_iff.1 (by omega)
    exact ne_nil_of_SP G v (hLS hpz) this
  have hqd : q.dropLast = pz := by rw [hq, List.dropLast_concat]
  refine ⟨insert q L, ?_, ?_, Finset.mem_insert_of_mem hvL, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.insert_subset hw hTγ
  · exact Finset.insert_subset hqS hLS
  · intro p hp hpv
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hqd]; exact Finset.mem_insert_of_mem hpz
    · exact Finset.mem_insert_of_mem (hcl p hp hpv)
  · intro p hp y hy
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hq, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact Finset.mem_insert_of_mem (hvert pz hpz y hy)
      · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hvert p hp y hy)
  · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hqL)]
    refine ⟨hinj, ?_⟩
    rw [hqe]
    intro h
    apply hwT
    rw [← himg]
    obtain ⟨p, hp, hpe⟩ := h
    rw [← hpe]
    exact Finset.mem_image_of_mem _ hp
  · rw [Finset.image_insert, himg, hqe]
  · 
    have hsub : L ⊆ insert q L := Finset.subset_insert _ _
    have hold : ∀ p ∈ L, ∀ p' ∈ L,
        Relation.ReflTransGen (RelIn A γ) (pathEndpoint v p) (pathEndpoint v p') →
        Relation.ReflTransGen (RelIn (redPathTree G A v) (insert q L)) p p' :=
      fun p hp p' hp' h => rtg_mono _ hsub (hred p hp p' hp' h)
    have hnew : ∀ p ∈ L,
        Relation.ReflTransGen (RelIn A γ) (pathEndpoint v p) w →
        Relation.ReflTransGen (RelIn (redPathTree G A v) (insert q L)) p q := by
      intro p hp hpw
      rcases hcase with hA | hno
      · have hpz' : Relation.ReflTransGen (RelIn A γ) (pathEndpoint v p) (pathEndpoint v pz) := by
          rw [hpze]
          exact hpw.tail ⟨hw, hTγ hz, hA.symm⟩
        refine (hold p hp pz hpz hpz').tail ⟨Finset.mem_insert_of_mem hpz,
          Finset.mem_insert_self _ _, ?_, ?_⟩
        · rw [pathTree_adj_iff]
          exact ⟨hLS hpz, hqS, Or.inl ⟨w, rfl⟩⟩
        · rw [hpze, hqe]; exact hA
      · exfalso
        have hpT : pathEndpoint v p ∈ T := by rw [← himg]; exact Finset.mem_image_of_mem _ hp
        obtain ⟨c, d, hc, hd, hcd⟩ := crossing _ T hpw hpT hwT
        exact hno c hc d hcd.2.1 hd hcd.2.2
    intro p hp p' hp' hpp'
    rcases Finset.mem_insert.1 hp with rfl | hp <;>
      rcases Finset.mem_insert.1 hp' with rfl | hp'
    · exact .refl
    · rw [hqe] at hpp'
      exact rtg_symm _ _ (hnew p' hp' (rtg_symm _ _ hpp'))
    · rw [hqe] at hpp'
      exact hnew p hp hpp'
    · exact hold p hp p' hp' hpp'
theorem inv_grow (γ : Finset (Fin m)) (hv : v ∈ γ) (hγ : ConnectedSet G γ) (hAG : A ≤ G) :
    ∀ n, ∀ T L, Inv G A v γ T L → v ∈ T → (γ \ T).card = n → ∃ L', Inv G A v γ γ L' := by
  intro n
  induction n with
  | zero =>
    intro T L hI _ hn
    have : T = γ := by
      apply Finset.Subset.antisymm hI.1
      intro x hx
      by_contra hxT
      have : x ∈ γ \ T := Finset.mem_sdiff.2 ⟨hx, hxT⟩
      rw [Finset.card_eq_zero] at hn
      simp [hn] at this
    exact ⟨L, this ▸ hI⟩
  | succ n ih =>
    intro T L hI hvT hn
    obtain ⟨w0, hw0⟩ : (γ \ T).Nonempty := by
      rw [← Finset.card_pos, hn]; exact Nat.succ_pos n
    have hconn := ((connectedSet_iff G γ).1 hγ).2 v hv w0 (Finset.mem_sdiff.1 hw0).1
    obtain ⟨c, d, hc, hd, hcd⟩ := crossing _ T hconn hvT (Finset.mem_sdiff.1 hw0).2
    have hstep : ∃ z w, z ∈ T ∧ w ∈ γ ∧ w ∉ T ∧ G.Adj z w ∧
        (A.Adj z w ∨ ∀ a ∈ T, ∀ b ∈ γ, b ∉ T → ¬ A.Adj a b) := by
      by_cases hex : ∃ a ∈ T, ∃ b ∈ γ, b ∉ T ∧ A.Adj a b
      · obtain ⟨a, ha, b, hb, hbT, hab⟩ := hex
        exact ⟨a, b, ha, hb, hbT, hAG hab, Or.inl hab⟩
      · push Not at hex
        exact ⟨c, d, hc, hcd.2.1, hd, hcd.2.2, Or.inr hex⟩
    obtain ⟨z, w, hz, hw, hwT, hzw, hcase⟩ := hstep
    obtain ⟨L', hI'⟩ := inv_step G A v γ T L hI z w hz hw hwT hzw hcase
    refine ih (insert w T) L' hI' (Finset.mem_insert_of_mem hvT) ?_
    have : γ \ T = insert w (γ \ insert w T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxT⟩
        by_cases hxw : x = w
        · exact Or.inl hxw
        · exact Or.inr ⟨hx, by tauto⟩
      · rintro (rfl | ⟨hx, hxT⟩)
        · exact ⟨hw, hwT⟩
        · exact ⟨hx, by tauto⟩
    rw [this, Finset.card_insert_of_notMem (by simp)] at hn
    omega
end Lift
section Final
variable {m : ℕ} (G A : SimpleGraph (Fin m)) (v : Fin m)
theorem final_K2 (γ : Finset (Fin m)) (L : Finset (List (Fin m))) (hI : Inv G A v γ γ L)
    (p q : List (Fin m)) (hp : p ∈ L) (hq : q ∈ L) :
    Relation.ReflTransGen (RelIn (redPathTree G A v) L) p q ↔
      Relation.ReflTransGen (RelIn A γ) (pathEndpoint v p) (pathEndpoint v q) := by
  obtain ⟨-, -, -, -, -, -, himg, hred⟩ := hI
  refine ⟨fun h => ?_, hred p hp q hq⟩
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine (ih hbc.1).tail ⟨?_, ?_, hbc.2.2.2⟩
    · rw [← himg]; exact Finset.mem_image_of_mem _ hbc.1
    · rw [← himg]; exact Finset.mem_image_of_mem _ hbc.2.1
theorem final_image_comp (γ : Finset (Fin m)) (L : Finset (List (Fin m)))
    (hI : Inv G A v γ γ L) (p : List (Fin m)) (hp : p ∈ L) :
    (compOf (redPathTree G A v) L p).image (pathEndpoint v) = compOf A γ (pathEndpoint v p) := by
  have himg := hI.2.2.2.2.2.2.1
  ext y
  simp only [compOf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq, hpq⟩, rfl⟩
    refine ⟨?_, (final_K2 G A v γ L hI p q hp hq).1 hpq⟩
    rw [← himg]; exact Finset.mem_image_of_mem _ hq
  · rintro ⟨hy, hpy⟩
    rw [← himg] at hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨q, ⟨hq, (final_K2 G A v γ L hI p q hp hq).2 hpy⟩, rfl⟩
theorem final_bij (γ : Finset (Fin m)) (L : Finset (List (Fin m))) (hI : Inv G A v γ γ L) :
    Set.BijOn (fun C : Finset (List (Fin m)) => C.image (pathEndpoint v))
      (components (redPathTree G A v) L : Set (Finset (List (Fin m))))
      (components A γ : Set (Finset (Fin m))) := by
  have hinj := hI.2.2.2.2.2.1
  have himg := hI.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨p, hpC⟩ := comp_nonempty _ hC
    have hpL := comp_subset _ hC hpC
    simp only [Finset.mem_coe] at hC ⊢
    rw [eq_compOf _ L C hC p hpC, final_image_comp G A v γ L hI p hpL]
    apply compOf_mem
    rw [← himg]; exact Finset.mem_image_of_mem _ hpL
  · intro C1 hC1 C2 hC2 h
    simp only [Finset.mem_coe] at hC1 hC2
    obtain ⟨p, hpC⟩ := comp_nonempty _ hC1
    have : pathEndpoint v p ∈ C2.image (pathEndpoint v) := by
      simp only at h; rw [← h]; exact Finset.mem_image_of_mem _ hpC
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 this
    have hqp : q = p := hinj (comp_subset _ hC2 hq) (comp_subset _ hC1 hpC) hqe
    exact comp_eq_of_mem _ L C1 C2 hC1 hC2 p hpC (hqp ▸ hq)
  · intro D hD
    simp only [Finset.mem_coe] at hD
    obtain ⟨y, hyD⟩ := comp_nonempty _ hD
    have hyγ := comp_subset _ hD hyD
    rw [← himg] at hyγ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hyγ
    refine ⟨compOf (redPathTree G A v) L p, compOf_mem _ L p hp, ?_⟩
    simp only
    rw [final_image_comp G A v γ L hI p hp, ← eq_compOf A γ D hD _ hyD]
theorem lift_exists (γ : Finset (Fin m)) (hv : v ∈ γ) (hγ : ConnectedSet G γ) (hAG : A ≤ G) :
    ∃ L : Finset (List (Fin m)), L ⊆ simplePaths G v ∧ [v] ∈ L ∧
      ConnectedSet (pathTree G v) L ∧
      Set.BijOn (pathEndpoint v) (L : Set (List (Fin m))) (γ : Set (Fin m)) ∧
      PreservesRedComponents G A v L γ ∧ L.image (pathEndpoint v) = γ := by
  obtain ⟨L, hI⟩ := inv_grow G A v γ hv hγ hAG _ {v} {[v]} (inv_start G A v γ hv)
    (Finset.mem_singleton_self v) rfl
  have hI' := hI
  obtain ⟨-, hLS, hvL, hcl, -, hinj, himg, -⟩ := hI'
  refine ⟨L, hLS, hvL, ?_, ⟨?_, hinj, ?_⟩, final_bij G A v γ L hI, himg⟩
  · rw [connectedSet_iff]
    refine ⟨⟨_, hvL⟩, ?_⟩
    have hr := root_reach G v (pathTree G v) L hLS hcl
      (fun p hp hpv => pathTree_adj_dropLast G v (hLS hp) hpv)
    intro p hp q hq
    exact (rtg_symm _ _ (hr p hp)).trans (hr q hq)
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    rw [← himg]; exact Finset.mem_image_of_mem _ hp
  · intro y hy
    simp only [Finset.mem_coe] at hy
    rw [← himg] at hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨p, hp, rfl⟩
theorem redWeight_eq (Δ : ℕ) (γ : Finset (Fin m)) (L : Finset (List (Fin m)))
    (hinj : Set.InjOn (pathEndpoint v) (L : Set (List (Fin m))))
    (hP : PreservesRedComponents G A v L γ) :
    redWeight (redPathTree G A v) Δ L = redWeight A Δ γ := by
  unfold redWeight
  obtain ⟨h1, h2, h3⟩ := hP
  refine Finset.prod_nbij (fun C => C.image (pathEndpoint v)) (fun C hC => h1 hC) h2 h3 ?_
  intro C hC
  have hCL := comp_subset _ hC
  rw [Finset.card_image_of_injOn (hinj.mono (by simpa using hCL))]
theorem criticalX_nonneg (Δ : ℕ) : 0 ≤ criticalX Δ := by
  unfold criticalX
  have h : ((Δ - 1 : ℕ) : ℝ) ≤ Real.sqrt (((Δ - 1 : ℕ) : ℝ) ^ 2 + 1) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  linarith
theorem redWeight_nonneg {V : Type} [DecidableEq V] (H : SimpleGraph V) (Δ : ℕ) (U : Finset V) :
    0 ≤ redWeight H Δ U := by
  unfold redWeight
  apply Finset.prod_nonneg
  intro C _
  have hx := criticalX_nonneg Δ
  split_ifs
  · unfold eta alpha; positivity
  · norm_num
theorem sum_compare_aux (hred : A ≤ G) (Δ : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (S1 : Finset (Finset (Fin m))) (S2 : Finset (Finset (List (Fin m))))
    (h1 : ∀ γ ∈ S1, v ∈ γ ∧ ConnectedSet G γ)
    (h2 : ∀ L, L ⊆ simplePaths G v → [v] ∈ L → ConnectedSet (pathTree G v) L → L ∈ S2) :
    ∑ γ ∈ S1, u ^ γ.card * redWeight A Δ γ ≤
      ∑ L ∈ S2, u ^ L.card * redWeight (redPathTree G A v) Δ L := by
  have hex : ∀ γ ∈ S1, ∃ L : Finset (List (Fin m)), L ⊆ simplePaths G v ∧ [v] ∈ L ∧
      ConnectedSet (pathTree G v) L ∧
      Set.BijOn (pathEndpoint v) (L : Set (List (Fin m))) (γ : Set (Fin m)) ∧
      PreservesRedComponents G A v L γ ∧ L.image (pathEndpoint v) = γ := by
    intro γ hγ
    exact lift_exists G A v γ (h1 γ hγ).1 (h1 γ hγ).2 hred
  choose! F hF using hex
  have hterm : ∀ γ ∈ S1, u ^ γ.card * redWeight A Δ γ =
      u ^ (F γ).card * redWeight (redPathTree G A v) Δ (F γ) := by
    intro γ hγ
    obtain ⟨-, -, -, hbij, hP, himg⟩ := hF γ hγ
    rw [redWeight_eq G A v Δ γ (F γ) hbij.2.1 hP]
    have hc := Finset.card_image_of_injOn hbij.2.1
    rw [himg] at hc
    rw [hc]
  have hFinj : Set.InjOn F (S1 : Set (Finset (Fin m))) := by
    intro a ha b hb hab
    rw [← (hF a ha).2.2.2.2.2, ← (hF b hb).2.2.2.2.2, hab]
  calc ∑ γ ∈ S1, u ^ γ.card * redWeight A Δ γ
      = ∑ γ ∈ S1, u ^ (F γ).card * redWeight (redPathTree G A v) Δ (F γ) :=
        Finset.sum_congr rfl hterm
    _ = ∑ L ∈ S1.image F, u ^ L.card * redWeight (redPathTree G A v) Δ L :=
        by rw [Finset.sum_image hFinj]
    _ ≤ ∑ L ∈ S2, u ^ L.card * redWeight (redPathTree G A v) Δ L := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro L hL
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hL
          obtain ⟨h1', h2', h3', -⟩ := hF γ hγ
          exact h2 _ h1' h2' h3'
        · intro L _ _
          exact mul_nonneg (pow_nonneg hu _) (redWeight_nonneg _ _ _)
theorem sum_compare (hred : A ≤ G) (Δ : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    connectedSum G A Δ Finset.univ v u ≤
      connectedSum (pathTree G v) (redPathTree G A v) Δ (simplePaths G v) [v] u := by
  unfold connectedSum
  apply sum_compare_aux G A v hred Δ u hu
  · intro γ hγ
    exact (Finset.mem_filter.1 hγ).2
  · intro L h1 h2 h3
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2, h3⟩
end Final
end SPE_TN36
open SharpPauliEntanglement.Exact in
theorem solution {m : ℕ} (G A : SimpleGraph (Fin m))
    (hred : A ≤ G) (v : Fin m) (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    (∀ γ : Finset (Fin m), v ∈ γ → ConnectedSet G γ →
      ∃ lift : Finset (List (Fin m)), lift ⊆ simplePaths G v ∧ [v] ∈ lift ∧
        ConnectedSet (pathTree G v) lift ∧
        Set.BijOn (pathEndpoint v) (lift : Set (List (Fin m))) (γ : Set (Fin m)) ∧
        PreservesRedComponents G A v lift γ) ∧
    (∀ u : ℝ, 0 ≤ u →
      connectedSum G A Δ Finset.univ v u ≤
        connectedSum (pathTree G v) (redPathTree G A v) Δ (simplePaths G v) [v] u) ∧
    (simplePaths G v : Set (List (Fin m))).Finite ∧
    ((pathTree G v).induce (simplePaths G v : Set (List (Fin m)))).IsTree ∧
    (pathChildren G v [v]).card = degree G v ∧
    (DegreeBound G Δ → ∀ p ∈ simplePaths G v, p ≠ [v] →
      (pathChildren G v p).card ≤ Δ - 1) := by
  refine ⟨?_, fun u hu => SPE_TN36.sum_compare G A v hred Δ u hu, Finset.finite_toSet _,
    SPE_TN36.isTree_pathTree G v, SPE_TN36.root_children G v,
    fun hD p hp hpv => SPE_TN36.children_le G v Δ hD p hp hpv⟩
  intro γ hv hγ
  obtain ⟨L, h1, h2, h3, h4, h5, -⟩ := SPE_TN36.lift_exists G A v γ hv hγ hred
  exact ⟨L, h1, h2, h3, h4, h5⟩
