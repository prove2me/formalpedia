-- Prove2me | solution 1 for OptCorrEqEFG.flat_threshold_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:30:22.497583+00:00
-- url     : https://prove2.me/submissions/f597849b-aa11-482a-9166-1dd26e281dc4

import Definitions.hex_77.hex_97.Def_OptCorrEqEFG_QBFDualThreshold
import Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData
open OptCorrEqEFG OptCorrEqEFG.EFG OptCorrEqEFG.DNFQBF Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (Φ : DNFQBF)
private abbrev eta : Φ.Player := ⟨0,by omega⟩
private abbrev form : Φ.Player := ⟨1,by omega⟩
private abbrev obj : Φ.Player := ⟨2,by omega⟩
private theorem eta_eq : (0 : Φ.Player) = eta Φ := by apply Fin.ext; simp [eta]
private theorem form_eq : (1 : Φ.Player) = form Φ := by apply Fin.ext; simp [form,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < Φ.numUniv+3)]

private theorem rank_lt {i j : Fin Φ.n} (hi : Φ.univ i = true) (hlt : i < j) :
    Φ.univRank i < Φ.univRank j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨i, by simp [hi,hlt], by simp⟩
  · intro k hk; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact ⟨hk.1,hk.2.trans hlt⟩
private theorem player_inj {i j : Fin Φ.n} (hi : Φ.univ i = true) (hj : Φ.univ j = true)
    (he : Φ.forallPlayer i hi = Φ.forallPlayer j hj) : i = j := by
  have := congrArg Fin.val he
  simp only [forallPlayer,Nat.add_right_inj] at this
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_lt Φ hi h).ne this).elim
  · exact h
  · exact ((rank_lt Φ hj h).ne this.symm).elim
private theorem ua (j : Fin Φ.n) (hj : Φ.univ j = true) :
    Φ.gameActs (Φ.forallPlayer j hj) = List.replicate j.val 2 ++ [3] := by
  have h : ∃ t : Fin Φ.n, ∃ ht : Φ.univ t = true, Φ.forallPlayer t ht = Φ.forallPlayer j hj := ⟨j,hj,rfl⟩
  obtain ⟨hh,hp⟩ := Classical.choose_spec h
  have eq := player_inj Φ hh hj hp
  have hn0 : (Φ.forallPlayer j hj).val ≠ 0 := by dsimp [forallPlayer];omega
  have hn1 : (Φ.forallPlayer j hj).val ≠ 1 := by dsimp [forallPlayer];omega
  simp only [gameActs,if_neg hn0,if_neg hn1,dif_pos h,eq]

private abbrev second (g : Φ.Gad) : Φ.Player := match g with
  | ⟨.compat _,_⟩ => form Φ
  | ⟨.know j _,h⟩ => Φ.forallPlayer j h.1
  | ⟨.doubt j,h⟩ => Φ.forallPlayer j h
private abbrev info (g : Φ.Gad) : ℕ := match g.val with
  | .compat _ => 0 | .know _ i => i.val | .doubt j => j.val
private theorem secSpec (g : Φ.Gad) : Φ.secKind g = NodeKind.player (second Φ g) (info Φ g) := by
  rcases g with ⟨g,h⟩; cases g <;> first | rfl | exact congrArg (fun p => NodeKind.player p 0) (form_eq Φ)
private theorem secIdx (g : Φ.Gad) : info Φ g < Φ.game.numInfo (second Φ g) := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [info,second,numInfo,game,gameActs,form]
  | know j i => have := h.2; simp [info,second,numInfo,game,ua]; omega
  | doubt j => change Φ.univ j = true at h; simp [info,second,numInfo,game,ua]
private theorem secNum (g : Φ.Gad) : Φ.game.numAct (second Φ g) (info Φ g) = Φ.secActs g.val := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [numAct,second,info,game,gameActs,form,secActs]
  | know j i =>
    have hj : i.val < j.val := h.2
    simp [numAct,second,info,game,ua,secActs,List.getElem?_append,hj]
  | doubt j => change Φ.univ j = true at h; simp [numAct,second,info,game,ua,secActs,List.getElem?_append]
private abbrev leaf (g : Φ.Gad) (b : Bool) (a : Fin (Φ.secActs g.val)) : Φ.Node :=
  .inr (.inr (.inr ⟨g,b,a⟩))
private abbrev root : Φ.Node := .inl ()
private abbrev first (g : Φ.Gad) : Φ.Node := .inr (.inl g)
private abbrev secondNode (g : Φ.Gad) (b : Bool) : Φ.Node := .inr (.inr (.inl (g,b)))

private def level : Φ.Node → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

private theorem incoming {v u : Φ.Node} {l} (he : Φ.game.inEdge v = some (u,l)) :
    (∃ g : Φ.Gad, v = first Φ g ∧ u = root Φ ∧ l = Sum.inl (1 / (Fintype.card Φ.Gad : ℚ))) ∨
    (∃ (g : Φ.Gad) (b : Bool), v = secondNode Φ g b ∧ u = first Φ g ∧ l = Sum.inr (litAct b)) ∨
    (∃ (g : Φ.Gad) (b : Bool) (a : Fin (Φ.secActs g.val)), v = leaf Φ g b a ∧ u = secondNode Φ g b ∧ l = Sum.inr a.val) := by
  rcases v with r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))
  · cases he
  · obtain ⟨rfl,rfl⟩ := Option.some.inj he |> Prod.mk.inj
    exact Or.inl ⟨g,rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Option.some.inj he |> Prod.mk.inj
    exact Or.inr (Or.inl ⟨g,b,rfl,rfl,rfl⟩)
  · obtain ⟨rfl,rfl⟩ := Option.some.inj he |> Prod.mk.inj
    exact Or.inr (Or.inr ⟨g,b,a,rfl,rfl,rfl⟩)

private theorem second_ne (g : Φ.Gad) : second Φ g ≠ (0 : Φ.Player) := by
  rcases g with ⟨g,h⟩;intro hn
  have he := congrArg Fin.val hn
  cases g <;> simp [second,form,forallPlayer] at he

private theorem qbf_pr : Φ.game.PerfectRecall := by
  have empty (i : Φ.Player) (I) (v : Φ.Node) (hv : Φ.game.InInfo i I v) : Φ.game.hist i v = [] := by
    rcases v with r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))
    · cases hv
    · have hc : Fintype.card Φ.Node = Fintype.card Φ.Gad + (Fintype.card (Φ.Gad × Bool) +
          Fintype.card (Σ g : Φ.Gad, Bool × Fin (Φ.secActs g.1))) + 1 := by
        simp only [Fintype.card_sum,Fintype.card_unit];omega
      have nilroot (k : ℕ) : Φ.game.pathAux k (root Φ) = [] := by cases k <;> rfl
      unfold hist path;rw [hc];simp only [pathAux]
      change List.filterMap _ (Φ.game.pathAux _ (root Φ) ++ [(_,_)]) = _
      rw [nilroot];simp [game]
    · change Φ.secKind g = _ at hv
      rw [secSpec] at hv;cases hv
      have hc : 2 ≤ Fintype.card Φ.Node := by
        letI : Nonempty Φ.Gad := ⟨g⟩
        simp only [Fintype.card_sum,Fintype.card_unit]
        have := Fintype.card_pos (α := Φ.Gad);omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hc
      have hn := second_ne Φ g
      have hnil (k : ℕ) : Φ.game.pathAux k (root Φ) = [] := by cases k <;> rfl
      simp only [hist,path,hk,Nat.add_comm 2 k,Nat.add_assoc,pathAux]
      change List.filterMap _ ((Φ.game.pathAux k (root Φ) ++ [(_,_)]) ++ [(_,_)]) = _
      rw [hnil];simp [game,Ne.symm hn]
    · cases hv
  exact fun i I u v hu hv => (empty i I u hu).trans (empty i I v hv).symm

private theorem qbf_wf (hn : 0 < Φ.n) (hm : 0 < Φ.m) : Φ.game.WellFormed := by
  classical
  letI : Nonempty Φ.Gad := ⟨⟨.compat ⟨0,hn⟩,trivial⟩⟩
  constructor
  · refine ⟨root Φ,rfl,?_⟩;rintro (r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))) h <;> first | rfl | cases h
  · refine ⟨level Φ,?_⟩;intro v u l he
    rcases incoming Φ he with ⟨g,rfl,rfl,rfl⟩|⟨g,b,rfl,rfl,rfl⟩|⟨g,b,a,rfl,rfl,rfl⟩ <;> simp [level]
  · intro v u l he
    rcases incoming Φ he with ⟨g,rfl,rfl,rfl⟩|⟨g,b,rfl,rfl,rfl⟩|⟨g,b,a,rfl,rfl,rfl⟩
    · rintro ⟨_,h⟩;cases h
    · rintro ⟨_,h⟩;cases h
    · rintro ⟨_,h⟩;change Φ.secKind g = _ at h;rw [secSpec] at h;cases h
  · intro v u l he hc
    rcases incoming Φ he with ⟨g,rfl,rfl,rfl⟩|⟨g,b,rfl,rfl,rfl⟩|⟨g,b,a,rfl,rfl,rfl⟩
    · exact ⟨_,rfl,by positivity⟩
    · cases hc
    · change Φ.secKind g = _ at hc;rw [secSpec] at hc;cases hc
  · intro u hc
    rcases u with r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))
    · cases r
      rw [Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
      have hnone (g : Φ.Gad) (b : Bool) : ¬ ∃ l, Φ.game.inEdge (secondNode Φ g b) = some (root Φ,l) := by simp [game]
      have hnone' (g : Φ.Gad) (b : Bool) (a : Fin (Φ.secActs g.val)) : ¬ ∃ l, Φ.game.inEdge (leaf Φ g b a) = some (root Φ,l) := by simp [game]
      simp [edgeProb,game,Fintype.card_ne_zero,Finset.sum_sigma,Fintype.sum_prod_type]
    · cases hc
    · change Φ.secKind g = _ at hc;rw [secSpec] at hc;cases hc
    · cases hc
  · intro u i I hu
    rcases u with r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))
    · cases hu
    · cases hu
      have hi := (Φ.gadVar g.val).isLt
      have ha : Φ.game.numAct (0 : Φ.Player) (Φ.gadVar g.val).val = 2 := by simp [numAct,game,gameActs,hi]
      rw [ha]
      refine ⟨by simpa [numInfo,game,gameActs] using hi,by decide,?_,?_⟩
      · intro v l he
        rcases incoming Φ he with ⟨_,_,h,_⟩|⟨g',b',_,h,rfl⟩|⟨_,_,_,_,h,_⟩
        · cases h
        · exact ⟨_,rfl,by cases b' <;> decide⟩
        · cases h
      · intro a ha
        interval_cases a
        all_goals
          first | refine ⟨secondNode Φ g false,rfl,?_⟩ | refine ⟨secondNode Φ g true,rfl,?_⟩
          intro v he;rcases incoming Φ he with ⟨_,_,h,_⟩|⟨g',b',rfl,h1,h2⟩|⟨_,_,_,_,h,_⟩
          · cases h
          · cases h1;cases b' <;> first | rfl | cases h2
          · cases h
    · change Φ.secKind g = _ at hu
      rw [secSpec] at hu;cases hu
      rw [secNum]
      refine ⟨secIdx Φ g,?_,?_,?_⟩
      · rcases g with ⟨g,h⟩;cases g <;> simp [secActs,hm]
      · intro v l he
        rcases incoming Φ he with ⟨_,_,h,_⟩|⟨_,_,_,h,_⟩|⟨g',b',a',_,h,rfl⟩
        · cases h
        · cases h
        · cases h;exact ⟨_,rfl,a'.isLt⟩
      · intro a ha
        refine ⟨leaf Φ g b ⟨a,ha⟩,rfl,?_⟩
        intro v he
        rcases incoming Φ he with ⟨_,_,h,_⟩|⟨_,_,_,h,_⟩|⟨g',b',a',rfl,h1,h2⟩
        · cases h
        · cases h
        · cases h1;cases h2;rfl
    · cases hu
  · intro i I hi
    by_cases h0 : i.val = 0
    · have hh : i = eta Φ := Fin.ext h0
      subst i
      have hI : I < Φ.n := by simpa [numInfo,game,gameActs,eta] using hi
      refine ⟨first Φ ⟨.compat ⟨I,hI⟩,trivial⟩,?_⟩
      change NodeKind.player (0 : Φ.Player) I = _;rw [eta_eq]
    by_cases h1 : i.val = 1
    · have hh : i = form Φ := Fin.ext h1
      subst i
      have hI : I = 0 := by simpa [numInfo,game,gameActs,form] using hi
      subst I
      refine ⟨secondNode Φ ⟨.compat ⟨0,hn⟩,trivial⟩ false,?_⟩
      change NodeKind.player (1 : Φ.Player) 0 = _;rw [form_eq]
    by_cases hex : ∃ j : Fin Φ.n, ∃ hj : Φ.univ j = true, Φ.forallPlayer j hj = i
    · obtain ⟨j,hj,rfl⟩ := hex
      have hI : I ≤ j.val := by simpa [numInfo,game,ua,Nat.lt_succ_iff] using hi
      rcases lt_or_eq_of_le hI with h|rfl
      · exact ⟨secondNode Φ ⟨.know j ⟨I,h.trans j.isLt⟩,hj,h⟩ false,rfl⟩
      · exact ⟨secondNode Φ ⟨.doubt j,hj⟩ false,rfl⟩
    · simp [numInfo,game,gameActs,h0,h1,hex] at hi

private theorem mem_gads (g : Φ.Gad) : g ∈ Φ.gadgetList := by
  classical
  unfold gadgetList
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i => apply List.mem_append_left;exact List.mem_map_of_mem (List.mem_finRange i)
  | know j i =>
    apply List.mem_append_right;apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_finRange _,?_⟩
    simp only [dif_pos hg.1];apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨i.val,hg.2⟩,List.mem_finRange _,rfl⟩
  | doubt j =>
    apply List.mem_append_right;apply List.mem_flatMap.mpr
    change Φ.univ j = true at hg
    exact ⟨j,List.mem_finRange _,by simp [hg]⟩

private theorem nodup_gads : Φ.gadgetList.Nodup := by
  classical
  unfold gadgetList;rw [List.nodup_append]
  refine ⟨List.Nodup.map (fun _ _ he => by simpa using congrArg Subtype.val he) (List.nodup_finRange _),?_,?_⟩
  · apply List.nodup_flatMap.mpr;constructor
    · intro j _;split_ifs
      next hj =>
        rw [List.nodup_append]
        refine ⟨List.Nodup.map (fun i k he => ?_) (List.nodup_finRange _),by simp,?_⟩
        · have hh := congrArg Subtype.val he;simp at hh;apply Fin.ext;exact hh
        · intro u hu v hv
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
          simp only [List.mem_singleton] at hv;subst v;intro he;cases he
      next => simp
    · apply (List.nodup_finRange Φ.n).imp
      intro j k hne g hj hk
      dsimp only at hj hk
      split_ifs at hj with h1 <;> try contradiction
      split_ifs at hk with h2 <;> try contradiction
      simp only [List.mem_append,List.mem_map,List.mem_singleton] at hj hk
      rcases hj with ⟨i,_,rfl⟩|rfl <;> rcases hk with ⟨r,_,h⟩|h <;>
        have hh := congrArg Subtype.val h <;> simp_all
  · intro g hg u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hu
    split_ifs at hj with h
    · simp only [List.mem_append,List.mem_map,List.mem_singleton] at hj
      rcases hj with ⟨k,_,rfl⟩|rfl <;> intro he <;> cases he
    · simp at hj

private theorem nodes_mem (v : Φ.Node) : v ∈ Φ.nodeList := by
  classical
  have memB (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  rcases v with r | (g | (⟨g,b⟩ | ⟨g,b,a⟩))
  · cases r;simp [nodeList]
  · simp [nodeList,mem_gads]
  · simp [nodeList,List.mem_product,mem_gads,memB]
  · simp [nodeList,List.mem_sigma,List.mem_product,mem_gads,memB]

private theorem nodes_nodup : Φ.nodeList.Nodup := by
  classical
  have h₂ : (Φ.gadgetList ×ˢ [false,true]).Nodup := (nodup_gads Φ).product (by decide)
  have h₃ : (Φ.gadgetList.sigma (fun g => [false,true] ×ˢ List.finRange (Φ.secActs g.val))).Nodup :=
    (nodup_gads Φ).sigma (fun g => List.Nodup.product (by decide) (List.nodup_finRange _))
  unfold nodeList
  simp only [List.nodup_append,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self,List.mem_append,List.mem_map,List.mem_singleton]
  have hA := (nodup_gads Φ).map (f := fun g => first Φ g) (by intro a b h;cases h;rfl)
  have hB := h₂.map (f := fun t => (Sum.inr (Sum.inr (Sum.inl t)) : Φ.Node)) (by intro a b h;cases h;rfl)
  have hC := h₃.map (f := fun t => (Sum.inr (Sum.inr (Sum.inr t)) : Φ.Node)) (by intro a b h;cases h;rfl)
  grind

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
private theorem order_levels : Φ.nodeList.Pairwise (fun u v => level Φ u ≤ level Φ v) := by
  unfold nodeList
  simp only [List.pairwise_append,List.pairwise_map,List.pairwise_cons,
      false_implies,implies_true,and_self,List.mem_append,List.mem_map,List.mem_singleton]
  have constRel {α : Type} (l : List α) (k : ℕ) : l.Pairwise (fun _ _ => k ≤ k) := by
    rw [List.pairwise_iff_getElem];intros;exact Nat.le_refl _
  refine ⟨⟨⟨by simp,constRel _ 1,?_⟩,constRel _ 2,?_⟩,constRel _ 3,?_⟩
  all_goals intros <;> grind [level]

local instance nodeBEq : BEq Φ.Node := @instBEqOfDecidableEq _ (Classical.decEq _)
local instance nodeLawful : LawfulBEq Φ.Node := by
  letI := Classical.decEq Φ.Node
  unfold nodeBEq
  infer_instance

private theorem parent_lt (v u : Φ.Node) (l) (he : Φ.game.inEdge v = some (u,l)) :
    Φ.nodeList.idxOf u < Φ.nodeList.idxOf v := by
  have hlev : level Φ u < level Φ v := by
    rcases incoming Φ he with ⟨g,rfl,rfl,rfl⟩|⟨g,b,rfl,rfl,rfl⟩|⟨g,b,a,rfl,rfl,rfl⟩ <;> simp [level]
  have hu : Φ.nodeList.idxOf u < Φ.nodeList.length := List.idxOf_lt_length_iff.mpr (nodes_mem Φ u)
  have hv : Φ.nodeList.idxOf v < Φ.nodeList.length := List.idxOf_lt_length_iff.mpr (nodes_mem Φ v)
  rcases lt_trichotomy (Φ.nodeList.idxOf u) (Φ.nodeList.idxOf v) with h | h | h
  · exact h
  · have h' : u = v := by
      calc u = Φ.nodeList[Φ.nodeList.idxOf u] := (List.getElem_idxOf hu).symm
           _ = Φ.nodeList[Φ.nodeList.idxOf v] := by congr 1
           _ = v := List.getElem_idxOf hv
    subst u;exact (lt_irrefl _ hlev).elim
  · have hh := List.pairwise_iff_getElem.mp (order_levels Φ) _ _ hv hu h
    simp only [List.getElem_idxOf] at hh;omega

private theorem gameFlatValid (hn : 0 < Φ.n) (hm : 0 < Φ.m) : Φ.flatThreshold.Valid := by
  exact ⟨flat_valid Φ.game Φ.nodeList (qbf_wf Φ hn hm) (qbf_pr Φ) (nodes_nodup Φ) (nodes_mem Φ) (parent_lt Φ),
    List.length_ofFn⟩

theorem solution (Φ : DNFQBF) (hn : 0 < Φ.n) (hm : 0 < Φ.m) :
    ∃ hv : Φ.flatThreshold.Valid, Φ.Represents ⟨Φ.flatThreshold,hv⟩ := by
  let e := flatEquiv Φ.game Φ.nodeList (nodes_nodup Φ) (nodes_mem Φ)
  refine ⟨gameFlatValid Φ hn hm,rfl,e,?_⟩
  have hh := flat_spec Φ.game Φ.nodeList (nodes_nodup Φ) (nodes_mem Φ)
  have ho : Φ.flatThreshold.omega = Φ.objΦ := by
    funext i;have hi : i.val < Φ.numUniv+3 := i.isLt
    change (List.ofFn Φ.objΦ).getD i.val 0 = Φ.objΦ i
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
    rfl
  apply Sigma.ext hh
  exact heq_of_eq ho
