-- Prove2me | solution 1 for OptCorrEqEFG.three_player_tree_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:05:56.502807+00:00
-- url     : https://prove2.me/submissions/593a0efa-0986-4766-8869-4dfce4765f07

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
open OptCorrEqEFG OptCorrEqEFG.EFG OptCorrEqEFG.ThreePlayer HZFixp.Main Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ThreeTreeProof
variable (D : NashData)
private abbrev root : Vertex D := .inl ()
private abbrev n₁ (a : Fin (D.ms 0)) : Vertex D := .inr (.inl a)
private abbrev n₂ (p : Fin (D.ms 0) × Fin (D.ms 1)) : Vertex D := .inr (.inr (.inl p))
private abbrev terminal (s : Profile D) : Vertex D := .inr (.inr (.inr s))
private def level : Vertex D → ℕ
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3

private theorem prof_eta (s : Profile D) : profile D (s 0) (s 1) (s 2) = s := by
  funext i;fin_cases i <;> rfl

private theorem incoming {v u : Vertex D} {l : ℚ ⊕ ℕ} (he : (tree D).inEdge v = some (u,l)) :
    (∃ a, v = n₁ D a ∧ u=root D ∧ l=.inr a.val) ∨
    (∃ a b, v=n₂ D (a,b) ∧ u=n₁ D a ∧ l=.inr b.val) ∨
    (∃ s, v=terminal D s ∧ u=n₂ D (s 0,s 1) ∧ l=.inr (s 2).val) := by
  rcases v with _|a|⟨a,b⟩|s
  · cases he
  · cases he;exact Or.inl ⟨_,rfl,rfl,rfl⟩
  · cases he;exact Or.inr (Or.inl ⟨_,_,rfl,rfl,rfl⟩)
  · cases he;exact Or.inr (Or.inr ⟨_,rfl,rfl,rfl⟩)

private theorem pos (h : D.IsInstance) (i : Fin 3) : 0 < D.ms i := by
  have hi : i.val < D.m.length := by rw [h.1];exact i.isLt
  have hp := h.2.1 D.m[i.val] (List.getElem_mem hi)
  simp [NashData.ms,List.getD_eq_getElem?_getD,hi];omega

private theorem wf (h : D.IsInstance) : (tree D).WellFormed := by
  constructor
  · refine ⟨root D,rfl,?_⟩;rintro (u|a|⟨a,b⟩|s) hh <;> first | rfl | cases hh
  · refine ⟨level D,?_⟩;intro v u l he
    rcases incoming D he with ⟨_,rfl,rfl,rfl⟩|⟨_,_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;> simp [level]
  · intro v u l he
    rcases incoming D he with ⟨_,rfl,rfl,rfl⟩|⟨_,_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;>
      rintro ⟨_,hu⟩ <;> cases hu
  · intro v u l _ hc;rcases u with _|_|⟨_,_⟩|_ <;> cases hc
  · rintro (_|_|⟨_,_⟩|_) hc <;> cases hc
  · intro u i I hu
    rcases u with z|a|⟨a,b⟩|s
    · cases z;cases hu
      refine ⟨Nat.zero_lt_succ 0,pos D h 0,?_,?_⟩
      · intro v l he;rcases incoming D he with ⟨t,rfl,-,rfl⟩|⟨_,_,_,he,_⟩|⟨_,_,he,_⟩
        · exact ⟨_,rfl,t.isLt⟩
        · cases he
        · cases he
      · intro k hk;refine ⟨n₁ D ⟨k,hk⟩,rfl,?_⟩
        intro v he;rcases incoming D he with ⟨t,rfl,-,hh⟩|⟨_,_,_,hh,_⟩|⟨_,_,hh,_⟩
        · have ht : k=t.val := Sum.inr.inj hh;subst k;rfl
        · cases hh
        · cases hh
    · cases hu
      refine ⟨Nat.zero_lt_succ 0,pos D h 1,?_,?_⟩
      · intro v l he;rcases incoming D he with ⟨_,_,hh,_⟩|⟨_,t,rfl,-,rfl⟩|⟨_,_,hh,_⟩
        · cases hh
        · exact ⟨_,rfl,t.isLt⟩
        · cases hh
      · intro k hk;refine ⟨n₂ D (a,⟨k,hk⟩),rfl,?_⟩
        intro v he;rcases incoming D he with ⟨_,_,hh,_⟩|⟨s,t,rfl,hh,hl⟩|⟨_,_,hh,_⟩
        · cases hh
        · have hs : a=s := Sum.inl.inj (Sum.inr.inj hh)
          have ht : k=t.val := Sum.inr.inj hl;subst k;subst s;rfl
        · cases hh
    · cases hu
      refine ⟨Nat.zero_lt_succ 0,pos D h 2,?_,?_⟩
      · intro v l he;rcases incoming D he with ⟨_,_,hh,_⟩|⟨_,_,_,hh,_⟩|⟨t,rfl,-,rfl⟩
        · cases hh
        · cases hh
        · exact ⟨_,rfl,(t 2).isLt⟩
      · intro k hk;refine ⟨terminal D (profile D a b ⟨k,hk⟩),rfl,?_⟩
        intro v he;rcases incoming D he with ⟨_,_,hh,_⟩|⟨_,_,_,hh,_⟩|⟨s,rfl,hh,hl⟩
        · cases hh
        · cases hh
        · have hp : (a,b) = (s 0,s 1) := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hh))
          have ht : k=(s 2).val := Sum.inr.inj hl
          cases hp;subst k;rw [prof_eta]
    · cases hu
  · intro i I hI
    have he : I=0 := by change I<1 at hI;omega
    subst I
    fin_cases i
    · exact ⟨root D,rfl⟩
    · exact ⟨n₁ D ⟨0,pos D h 0⟩,rfl⟩
    · exact ⟨n₂ D (⟨0,pos D h 0⟩,⟨0,pos D h 1⟩),rfl⟩

private theorem pr : (tree D).PerfectRecall := by
  have h0 (k) : (tree D).pathAux k (root D) = [] := by cases k <;> rfl
  have h1 (k) (a) :
      ((tree D).pathAux k (n₁ D a)).filterMap (fun e =>
        match (tree D).kind e.1,e.2 with
        | .player j I,.inr b => if j=(1:Fin 3) then some (I,b) else none | _,_ => none) = [] := by
    cases k with
    | zero => rfl
    | succ k => change (( (tree D).pathAux k (root D) ++ [_]).filterMap _) = [];rw [h0];rfl
  have hx (i : Fin 3) (I : ℕ) (v : Vertex D) (hv : (tree D).InInfo i I v) : (tree D).hist i v = [] := by
    rcases v with u|a|⟨a,b⟩|s
    · cases u;cases hv;unfold hist path;rw [show Sum.inl () = root D from rfl,h0];rfl
    · cases hv;unfold hist path;generalize Fintype.card (Vertex D) = k
      cases k with
      | zero => rfl
      | succ k => change (((tree D).pathAux k (root D) ++ [_]).filterMap _) = [];rw [h0];rfl
    · cases hv
      unfold hist path
      generalize Fintype.card (Vertex D) = k
      cases k with
      | zero => rfl
      | succ k =>
        change (( (tree D).pathAux k (n₁ D a) ++ [_]).filterMap _) = []
        rw [List.filterMap_append];cases k with
        | zero => rfl
        | succ k =>
          change (( (tree D).pathAux k (root D) ++ [_]).filterMap _) ++ _ = []
          rw [h0];rfl
    · cases hv
  intro i I u v hu hv;rw [hx i I u hu,hx i I v hv]

private theorem profiles_inj :
    Function.Injective (fun p : (Fin (D.ms 0) × Fin (D.ms 1)) × Fin (D.ms 2) =>
      profile D p.1.1 p.1.2 p.2) := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ he
  have h0 : a=d := congrFun he 0
  have h1 : b=e := congrFun he 1
  have h2 : c=f := congrFun he 2
  cases h0;cases h1;cases h2;rfl

private theorem nodes_mem (v : Vertex D) : v ∈ vertices D := by
  rcases v with u|a|⟨a,b⟩|s
  · cases u;simp [vertices]
  · simp [vertices]
  · simp [vertices,List.mem_product]
  · simp only [vertices,List.mem_append,List.mem_map,List.mem_singleton,List.mem_product]
    right;exact ⟨((s 0,s 1),s 2),(by simp [List.mem_product]),congrArg (terminal D) (prof_eta D s)⟩

private theorem nodes_nodup : (vertices D).Nodup := by
  have n0 := List.nodup_finRange (D.ms 0)
  have n1 := List.nodup_finRange (D.ms 1)
  have n2 := List.nodup_finRange (D.ms 2)
  have hA := n0.map (f := n₁ D) (fun _ _ hh => Sum.inl.inj (Sum.inr.inj hh))
  have hB := (n0.product n1).map (f := n₂ D) (fun _ _ hh => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hh)))
  have hC := ((n0.product n1).product n2).map
    (f := fun p => terminal D (profile D p.1.1 p.1.2 p.2))
    (fun _ _ hh => profiles_inj D (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))))
  unfold vertices
  simp only [List.nodup_append,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_self,List.mem_append,List.mem_map,List.mem_singleton]
  grind

private theorem order_levels : (vertices D).Pairwise (fun u v => level D u ≤ level D v) := by
  unfold vertices
  simp only [List.pairwise_append,List.pairwise_map,List.pairwise_cons,
      false_implies,implies_true,and_self,List.mem_append,List.mem_map,List.mem_singleton]
  have cl {α : Type} (l : List α) (k : ℕ) : l.Pairwise (fun _ _ => k ≤ k) := by
    rw [List.pairwise_iff_getElem];intros;exact Nat.le_refl _
  refine ⟨⟨⟨by simp,cl _ 1,?_⟩,cl _ 2,?_⟩,cl _ 3,?_⟩
  all_goals intros <;> grind [level]

local instance : BEq (Vertex D) := instBEqOfDecidableEq

private theorem parent_lt (v u : Vertex D) (l) (he : (tree D).inEdge v = some (u,l)) :
    (vertices D).idxOf u < (vertices D).idxOf v := by
  have hlev : level D u < level D v := by
    rcases incoming D he with ⟨g,rfl,rfl,rfl⟩|⟨g,b,rfl,rfl,rfl⟩|⟨g,rfl,rfl,rfl⟩ <;> simp [level]
  have hu : (vertices D).idxOf u < (vertices D).length := List.idxOf_lt_length_iff.mpr (nodes_mem D u)
  have hv : (vertices D).idxOf v < (vertices D).length := List.idxOf_lt_length_iff.mpr (nodes_mem D v)
  rcases lt_trichotomy ((vertices D).idxOf u) ((vertices D).idxOf v) with h | h | h
  · exact h
  · have h' : u = v := by
      calc u = (vertices D)[(vertices D).idxOf u] := (List.getElem_idxOf hu).symm
           _ = (vertices D)[(vertices D).idxOf v] := by congr 1
           _ = v := List.getElem_idxOf hv
    subst u;exact (lt_irrefl _ hlev).elim
  · have hh := List.pairwise_iff_getElem.mp (order_levels D) _ _ hv hu h
    simp only [List.getElem_idxOf] at hh;omega

section Relabel
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (G : EFG V) (e : V ≃ W)

private theorem rel_path (v : V) : (G.relabel e).path (e v) = (G.path v).map (fun (u,l) => (e u,l)) := by
  have aux (k : ℕ) (v : V) : (G.relabel e).pathAux k (e v) = (G.pathAux k v).map (fun (u,l) => (e u,l)) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,relabel,he]
      | some pl => obtain ⟨u,l⟩ := pl;simp [pathAux,relabel,he];exact ih u
  unfold path;rw [← Fintype.card_congr e];exact aux _ _

private theorem rel_h (i : Fin G.n) (v : V) : (G.relabel e).hist i (e v) = G.hist i v := by
  unfold hist;rw [rel_path];simp [List.filterMap_map,relabel]
  congr 1;funext x;rcases x with ⟨u,l⟩;cases hk : G.kind u <;> cases l <;> rfl
private theorem rel_in (v u : V) (l) : (G.relabel e).inEdge (e v) = some (e u,l) ↔ G.inEdge v = some (u,l) := by
  cases he : G.inEdge v with
  | none => simp [relabel,he]
  | some p => obtain ⟨w,k⟩ := p;simp [relabel,he]
private theorem rel_ki (v : V) : (G.relabel e).kind (e v) = G.kind v := by simp [relabel]
private theorem rel_ep (v : V) : (G.relabel e).edgeProb (e v) = G.edgeProb v := by
  unfold edgeProb; cases he : G.inEdge v with
  | none => simp [relabel,he]
  | some p => rcases p with ⟨u,q|a⟩ <;> simp [relabel,he]
private theorem rel_valid (hw : G.WellFormed) (hp : G.PerfectRecall) :
    (G.relabel e).WellFormed ∧ (G.relabel e).PerfectRecall := by
  classical
  constructor
  · constructor
    · obtain ⟨r,hr,hu⟩ := hw.root_unique
      refine ⟨e r,by simp [relabel,hr],?_⟩
      intro z;obtain ⟨u,rfl⟩ := e.surjective z
      intro hz;apply congrArg e;apply hu;simpa [relabel] using hz
    · obtain ⟨r,hr⟩ := hw.acyclic
      refine ⟨r ∘ e.symm,?_⟩;intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he;simpa using hr v u l ((rel_in G e v u l).mp he)
    · intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he hL;obtain ⟨uu,hu⟩ := hL;exact hw.leaf_noChild _ _ _ ((rel_in G e _ _ _).mp he) ⟨uu,(rel_ki G e u).symm.trans hu⟩
    · intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he hc;apply hw.chance_label _ _ _ ((rel_in G e _ _ _).mp he);simpa [IsChance,rel_ki] using hc
    · intro w;obtain ⟨u,rfl⟩ := e.surjective w
      intro hc;have h := hw.chance_sum u (by simpa [IsChance,rel_ki] using hc)
      rw [Finset.sum_filter] at h ⊢;rw [← e.sum_comp];simpa only [rel_in,rel_ep] using h
    · intro w i I;obtain ⟨u,rfl⟩ := e.surjective w
      intro hu;obtain ⟨h1,h2,h3,h4⟩ := hw.player_node u i I (by simpa [InInfo,rel_ki] using hu)
      refine ⟨h1,h2,?_,?_⟩
      · intro z l;obtain ⟨v,rfl⟩ := e.surjective z;intro he;exact h3 v l ((rel_in G e _ _ _).mp he)
      · intro a ha;obtain ⟨v,hv,uniq⟩ := h4 a ha
        refine ⟨e v,(rel_in G e _ _ _).mpr hv,?_⟩
        intro z;obtain ⟨t,rfl⟩ := e.surjective z;intro he;exact congrArg e (uniq _ ((rel_in G e _ _ _).mp he))
    · intro i I hi;obtain ⟨u,hu⟩ := hw.info_nonempty i I hi
      exact ⟨e u,by simpa [InInfo,rel_ki] using hu⟩
  · intro i I z w
    obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
    simp only [InInfo,rel_ki,rel_h];exact hp i I v u

end Relabel

section Flatten
variable {V : Type} [DecidableEq V] (G : EFG V) (L : List V)
private def flatEquiv (hd : L.Nodup) (hm : ∀ v, v ∈ L) : V ≃ Fin (G.toFlat L).nodes.length :=
  (hd.getEquivOfForallMemList L hm).symm.trans (finCongr (by simp [toFlat]))
private theorem eq_idx (hd : L.Nodup) (hm : ∀ v, v ∈ L) (v : V) :
    (flatEquiv G L hd hm v).val = L.idxOf v := rfl

private theorem at_flat (hd : L.Nodup) (hm : ∀ v, v ∈ L) (v : V) :
    (G.toFlat L).nodes.get (flatEquiv G L hd hm v) =
    (match G.kind v with
      | .leaf u => FlatKind.leaf (List.ofFn u)
      | .chance => FlatKind.chance
      | .player i I => FlatKind.player i.val I,
    (G.inEdge v).map (fun (u,l) => (L.idxOf u,l))) := by
  simp [List.get_eq_getElem,toFlat,flatEquiv,List.Nodup.getEquivOfForallMemList,hm,List.idxOf_lt_length_iff.mpr (hm v)]
  cases G.kind v <;> rfl

private theorem flat_spec (hd : L.Nodup) (hm : ∀ v, v ∈ L) :
    (G.toFlat L).toEFG = G.relabel (flatEquiv G L hd hm) := by
  let e := flatEquiv G L hd hm
  have hk (v : V) : (G.toFlat L).toEFG.kind (e v) = G.kind v := by
    unfold EFGData.toEFG
    simp only [e,at_flat]
    cases h : G.kind v with
    | leaf u => apply congrArg NodeKind.leaf;funext i;have hl : i.val < G.n := i.isLt;simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hl]
    | chance => rfl
    | player i I => simp [toFlat,i.isLt]
  have he (v : V) : (G.toFlat L).toEFG.inEdge (e v) = (G.inEdge v).map (fun (u,l) => (e u,l)) := by
    unfold EFGData.toEFG;simp only [e,at_flat]
    cases h : G.inEdge v with
    | none => rfl
    | some p =>
      obtain ⟨u,l⟩ := p
      have hl := (flatEquiv G L hd hm u).isLt
      simp only [eq_idx] at hl
      simp [hl,eq_idx,Prod.ext_iff,Fin.ext_iff]
  have ha (i : Fin G.n) : (G.toFlat L).toEFG.acts i = G.acts i := by
    simp [EFGData.toEFG,toFlat,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt]
  have hk' : (G.toFlat L).toEFG.kind = (G.relabel e).kind := funext fun w => by
    obtain ⟨v,rfl⟩ := e.surjective w;rw [hk];simp [relabel]
  have he' : (G.toFlat L).toEFG.inEdge = (G.relabel e).inEdge := funext fun w => by
    obtain ⟨v,rfl⟩ := e.surjective w;rw [he];simp [relabel]
  have ha' : (G.toFlat L).toEFG.acts = (G.relabel e).acts := funext ha
  exact congr(EFG.mk G.n $ha' $hk' $he')

private theorem flat_valid [Fintype V] (hw : G.WellFormed) (hp : G.PerfectRecall)
    (hd : L.Nodup) (hm : ∀ v, v ∈ L)
    (ho : ∀ v u l, G.inEdge v = some (u,l) → L.idxOf u < L.idxOf v) : (G.toFlat L).Valid := by
  let e := flatEquiv G L hd hm
  refine ⟨by simp [toFlat],?_,?_,?_⟩
  · intro p h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    cases hk : G.kind v <;> simp [toFlat,hk]
  · intro z n l;obtain ⟨v,rfl⟩ := e.surjective z
    simp only [e,at_flat,eq_idx]
    cases he : G.inEdge v with
    | none => simp
    | some pl =>
      obtain ⟨u,b⟩ := pl
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩;exact ho v u b he
  · rw [flat_spec G L hd hm];exact rel_valid G e hw hp
end Flatten

private theorem flatValid (hd : D.IsInstance) : (flatGame D).Valid := flat_valid _ _ (wf D hd) (pr D) (nodes_nodup D) (nodes_mem D) (parent_lt D)
namespace RelNash
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : EFG V) (e : V ≃ W)

private theorem payEq (τ : G.BProf) (i : Fin G.n) : (G.relabel e).bexpPay τ i = G.bexpPay τ i := by
  classical
  unfold bexpPay leaves
  rw [Finset.sum_filter,Finset.sum_filter,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  have hl : (G.relabel e).IsLeaf (e v) ↔ G.IsLeaf v := by simp [IsLeaf,relabel]
  have hu : (G.relabel e).util (e v) i = G.util v i := by simp [util,relabel];cases G.kind v <;> rfl
  have hr : (G.relabel e).reach τ (e v) = G.reach τ v := by
    unfold reach;rw [rel_path,List.map_map];congr 1;apply List.map_congr_left
    rintro ⟨u,l⟩ _;simp only [Function.comp_apply,edgeWeight,relabel,Equiv.symm_apply_apply]
    cases G.kind u <;> cases l <;> rfl
  simp only [hl,hr,hu]

private theorem nashEq (τ : G.BProf) : (G.relabel e).IsNash τ ↔ G.IsNash τ := by
  unfold IsNash
  simp only [payEq];rfl

private theorem totalEq (q : ℚ) :
    (∃ τ : (G.relabel e).BProf, (G.relabel e).IsBehavioral τ ∧ (G.relabel e).IsNash τ ∧
      (q : ℝ) ≤ ∑ i, (G.relabel e).bexpPay τ i) ↔
    ∃ τ : G.BProf, G.IsBehavioral τ ∧ G.IsNash τ ∧ (q : ℝ) ≤ ∑ i, G.bexpPay τ i := by
  simp only [nashEq,payEq];rfl
end RelNash
private abbrev Mixed := (i : Fin 3) → Fin (D.ms i) → ℝ
private def mixed (τ : (tree D).BProf) : Mixed D := fun i a => τ i ⟨0,Nat.zero_lt_succ 0⟩ a
private def beh (σ : Mixed D) : (tree D).BProf := fun i J a =>
  σ i ⟨a.val,by fin_cases J;exact a.isLt⟩

private theorem beh_mixed (τ : (tree D).BProf) : beh D (mixed D τ) = τ := by
  funext i J a;fin_cases J;rfl
private theorem mixed_beh (σ : Mixed D) : mixed D (beh D σ) = σ := rfl

private theorem bh_valid (τ : (tree D).BProf) :
    (tree D).IsBehavioral τ ↔ AGT.IsMixedProfile (mixed D τ) := by
  constructor
  · intro h i;exact h i ⟨0,Nat.zero_lt_succ 0⟩
  · intro h i J;fin_cases J;exact h i

private theorem pure_card (s : Profile D) : 3 ≤ Fintype.card (Vertex D) := by
  let f : Fin 3 → Vertex D := ![.inl (),.inr (.inl (s 0)),.inr (.inr (.inl (s 0,s 1)))]
  have hf : Function.Injective f := by
    intro i j hij;fin_cases i <;> fin_cases j <;> simp_all [f]
  simpa using Fintype.card_le_of_injective f hf

private theorem reach_leaf (τ : (tree D).BProf) (s : Profile D) :
    (tree D).reach τ (.inr (.inr (.inr s))) = AGT.profileProb (mixed D τ) s := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (pure_card D s)
  have hc : Fintype.card (Vertex D) = k+1+1+1 := by omega
  have hr : (tree D).pathAux k (.inl ()) = [] := by cases k <;> rfl
  simp only [tree] at hr
  simp only [reach,path,hc,pathAux,tree,hr,List.nil_append,List.cons_append]
  simp [hr,tree,edgeWeight,bval,numInfo,numAct,mixed,AGT.profileProb,Fin.prod_univ_three,
    (s 0).isLt,(s 1).isLt,(s 2).isLt,mul_assoc]

private theorem expected (τ : (tree D).BProf) (i : Fin 3) :
    (tree D).bexpPay τ i = AGT.expectedPayoff D.payoff (mixed D τ) i := by
  classical
  unfold bexpPay AGT.expectedPayoff
  symm
  apply Finset.sum_bij (fun (s : Profile D) _ => Sum.inr (Sum.inr (Sum.inr s)))
  · intro s _;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,rfl⟩⟩
  · intro _ _ _ _;simp
  · rintro (u|a|p|s) hv
    · obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hv).2;cases hu
    · obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hv).2;cases hu
    · obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hv).2;cases hu
    · exact ⟨s,Finset.mem_univ _,rfl⟩
  · intro s _;rw [reach_leaf];rfl

private theorem mixed_nash (τ : (tree D).BProf) :
    (tree D).IsBehavioral τ ∧ (tree D).IsNash τ ↔ AGT.IsMixedNash D.payoff (mixed D τ) := by
  constructor
  · rintro ⟨ht,hn⟩
    refine ⟨(bh_valid D τ).mp ht,?_⟩
    intro i p hp
    let σ := Function.update (mixed D τ) i p
    have hh : (tree D).IsBStrat (i:=i) (beh D σ i) := by
      intro J;fin_cases J;change AGT.IsLottery (σ i)
      simpa [σ] using hp
    have he : (tree D).bdeviate τ i (beh D σ i) = beh D σ := by
      funext j;by_cases h : j=i
      · subst j;exact Function.update_self ..
      · rw [bdeviate,Function.update_of_ne h];funext J a;fin_cases J;change _ = Function.update (mixed D τ) i p j _;rw [Function.update_of_ne h];rfl
    have hu := hn i _ hh
    rw [he,expected,expected,mixed_beh] at hu
    exact hu
  · rintro ⟨ht,hn⟩
    refine ⟨(bh_valid D τ).mpr ht,?_⟩
    intro i p hp
    have hs : AGT.IsLottery (fun a : Fin (D.ms i) => p ⟨0,Nat.zero_lt_succ 0⟩ a) := hp ⟨0,Nat.zero_lt_succ 0⟩
    rw [expected D,expected D]
    have he : mixed D ((tree D).bdeviate τ i p) =
        Function.update (mixed D τ) i (fun a => p ⟨0,Nat.zero_lt_succ 0⟩ a) := by
      funext j a;by_cases h : j=i
      · subst j;simp [mixed,bdeviate]
      · simp [h,mixed,bdeviate,Function.update_of_ne]
    rw [he];exact hn i _ hs

private theorem totalNash (D : NashData) (q : ℚ) :
    (∃ τ : (flatGame D).toEFG.BProf, (flatGame D).toEFG.IsBehavioral τ ∧
        (flatGame D).toEFG.IsNash τ ∧ (q : ℝ) ≤ ∑ i, (flatGame D).toEFG.bexpPay τ i) ↔
    ∃ σ : Mixed D, AGT.IsMixedNash D.payoff σ ∧ (q : ℝ) ≤ ∑ i, AGT.expectedPayoff D.payoff σ i := by
  unfold flatGame
  have fs := flat_spec (tree D) (vertices D) (nodes_nodup D) (nodes_mem D)
  rw [fs,RelNash.totalEq]
  constructor
  · rintro ⟨τ,hv,hn,hl⟩
    change (q : ℝ) ≤ ∑ i : Fin 3, (tree D).bexpPay τ i at hl
    exact ⟨mixed D τ,(mixed_nash D τ).mp ⟨hv,hn⟩,by simpa only [expected,Fin.sum_univ_three] using hl⟩
  · rintro ⟨σ,hs,hl⟩
    have hn := (mixed_nash D (beh D σ)).mpr (by simpa only [mixed_beh] using hs)
    refine ⟨beh D σ,hn.1,hn.2,?_⟩
    change (q : ℝ) ≤ ∑ i : Fin 3, (tree D).bexpPay (beh D σ) i
    simpa only [expected,mixed_beh,Fin.sum_univ_three] using hl

end ThreeTreeProof

open ThreeTreeProof
theorem solution (D : NashInst) (q : ℚ) :
    ∃ hv : (ThrData.mk (flatGame D.1) [1,1,1] q).Valid,
      ThresholdNash ⟨⟨flatGame D.1,[1,1,1],q⟩,hv⟩ ↔
      ∃ σ : (i : Fin 3) → Fin (D.1.ms i) → ℝ, AGT.IsMixedNash D.1.payoff σ ∧
        (q : ℝ) ≤ ∑ i, AGT.expectedPayoff D.1.payoff σ i := by
  let x : ThrData := ⟨flatGame D.1,[1,1,1],q⟩
  have hv : x.Valid := ⟨flatValid D.1 D.2,rfl⟩
  refine ⟨hv,?_⟩
  have weights : ∀ i : Fin x.game.toEFG.n, x.omega i = 1 := by
    intro i;change Fin 3 at i;fin_cases i <;> rfl
  change (∃ τ : x.game.toEFG.BProf, x.game.toEFG.IsBehavioral τ ∧ x.game.toEFG.IsNash τ ∧ (q : ℝ) ≤ x.game.toEFG.bexpObj τ x.omega) ↔ _
  simp only [bexpObj,weights,Rat.cast_one,one_mul]
  exact totalNash D.1 q
