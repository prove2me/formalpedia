-- Prove2me | solution 1 for CombOpt.TJoin.proposition_5_26
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:40.625377+00:00
-- url     : https://prove2.me/submissions/df6afc42-c143-40b9-9d1b-bfd8c86f03f9

import Mathlib
import Definitions.hex_b7.hex_a1.Def_CombOpt_TJoin_Graph
import Definitions.hex_ed.hex_e1.Def_CombOpt_TJoin_Graph_cut
import Definitions.hex_08.hex_a2.Def_CombOpt_TJoin_Graph_IsTJoin
import Definitions.hex_0c.hex_fc.Def_CombOpt_TJoin_Graph_IsSimplePath
import Definitions.hex_39.hex_48.Def_CombOpt_TJoin_Graph_IsShortestPath
import Definitions.hex_43.hex_24.Def_CombOpt_TJoin_IsPairedPathUnion
import Theorems.hex_a0.hex_1b.Thm_CombOpt_TJoin_cut_parity
import Theorems.hex_f1.hex_ca.Thm_CombOpt_TJoin_proposition_5_24
open CombOpt.TJoin
open scoped symmDiff

section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : CombOpt.TJoin.Graph V E)
private abbrev follows (es : List E) (vs : List V) := List.Forall₂ (fun (e : E) (p : V × V) => G.ends e = s(p.1,p.2)) es (vs.zip vs.tail)

private lemma ends_in_vertices {es : List E} {l : List V} {a : V} (h : follows G es (a::l)) {e} (he : e ∈ es) {v} (hv : v ∈ G.ends e) : v ∈ a::l := by
  induction l generalizing a es with
  | nil => simp [follows] at h; subst es; simp at he
  | cons b l ih =>
    change List.Forall₂ _ es ((a,b)::((b::l).zip l)) at h
    cases h with | cons h ht =>
      rcases List.mem_cons.mp he with rfl|hr
      · rw [h,Sym2.mem_iff] at hv; simpa using (Or.imp_right (fun e => Or.inl e) hv : v = a ∨ v = b ∨ v ∈ l)
      · exact List.mem_cons_of_mem _ (ih ht hr)

private lemma edge_cut {e : E} {a b v : V} (hab : a ≠ b) (h : G.ends e = s(a,b)) : e ∈ G.cut {v} ↔ v = a ∨ v = b := by
  simp only [CombOpt.TJoin.Graph.cut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Finset.mem_compl,h,Sym2.mem_iff]; aesop

private lemma path_degree {es : List E} {l : List V} {a z : V} (h : follows G es (a::l)) (nd : (a::l).Nodup) (hz : (a::l).getLast? = some z) (v : V) :
    ((es.toFinset ∩ G.cut {v}).card + (if v = a then 1 else 0) + (if v = z then 1 else 0)) % 2 = 0 := by
  induction l generalizing a es with
  | nil => simp [follows] at h; subst es; simp at hz; subst z; by_cases hv : v = a <;> simp [hv]
  | cons b l ih =>
    change List.Forall₂ _ es ((a,b)::((b::l).zip l)) at h
    cases h with | @cons e _ et _ eh ht =>
      have ab : a ≠ b := fun he => nd.notMem (by simp [he])
      have fresh : e ∉ et.toFinset := by intro he; apply nd.notMem; apply ends_in_vertices G ht (List.mem_toFinset.mp he) (v := a); simp [eh]
      have tail := ih ht nd.tail (by simpa using hz)
      have cr := edge_cut G (v := v) ab eh
      by_cases hc : e ∈ G.cut {v}
      · rw [List.toFinset_cons,Finset.insert_inter_of_mem hc,Finset.card_insert_of_notMem (by exact fun he => fresh (Finset.mem_inter.mp he).1)]
        rcases cr.mp hc with rfl|rfl <;> simp [ab,Ne.symm ab] at tail ⊢ <;> split_ifs at * <;> omega
      · rw [List.toFinset_cons,Finset.insert_inter_of_notMem hc]; have ha : v ≠ a := fun hh => hc (cr.mpr (Or.inl hh)); have hb : v ≠ b := fun hh => hc (cr.mpr (Or.inr hh)); simpa [ha,hb] using tail

private lemma path_join {a b : V} {P : Finset E} (ne : a ≠ b) (h : G.IsSimplePath a b P) : G.IsTJoin {a,b} P := by
  obtain ⟨vs,es,nd,hh,hl,edges,rfl⟩ := h
  cases vs with
  | nil => simp at hh
  | cons u l => simp at hh; subst u; intro v; have H := path_degree G edges nd hl v; change _ % 2 = _ % 2; by_cases ha : v = a <;> by_cases hb : v = b <;> simp_all [Finset.inter_singleton_of_mem,Finset.inter_singleton_of_notMem] <;> omega
end

section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : CombOpt.TJoin.Graph V E)
private abbrev simpleOf (J : Finset E) := SimpleGraph.fromEdgeSet (G.ends '' (J : Set E))
private lemma lift_walk {J : Finset E} {a b : V} (w : (simpleOf G J).Walk a b) : ∃ es : List E, follows G es w.support ∧ es.toFinset ⊆ J := by
  induction w with
  | nil => exact ⟨[],.nil,by simp⟩
  | @cons u v z adj w ih =>
    obtain ⟨e,he,ee⟩ := adj.1
    obtain ⟨es,hh,sub⟩ := ih; refine ⟨e::es,?_,by simpa using Finset.insert_subset he sub⟩
    change List.Forall₂ _ (e::es) ((u::w.support).zip w.support)
    conv in (u :: w.support).zip w.support => rw [← w.cons_tail_support]; simp only [List.zip_cons_cons, List.zip_cons_cons]
    exact .cons ee (by simpa using hh)

private lemma find_path {T : Finset V} {J : Finset E} {a : V} (ha : a ∈ T)
    (parity : ∀ S, (J ∩ G.cut S).card ≡ (S ∩ T).card [MOD 2]) :
    ∃ b ∈ T, a ≠ b ∧ ∃ P ⊆ J, G.IsSimplePath a b P := by
  classical
  let H := simpleOf G J
  let S := Finset.univ.filter (H.Reachable a)
  have ms (v) : v ∈ S ↔ H.Reachable a v := by simp [S]
  have nocut : J ∩ G.cut S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he; obtain ⟨hj,hc⟩ := Finset.mem_inter.mp he
    obtain ⟨⟨u,hu,eu⟩,v,hv,ev⟩ := (Finset.mem_filter.mp hc).2
    have hn := Finset.mem_compl.mp hv
    have ne : u ≠ v := fun eq => hn (eq ▸ hu)
    have adj : H.Adj u v := ⟨⟨e,hj,(Sym2.mem_and_mem_iff ne).mp ⟨eu,ev⟩⟩,ne⟩
    exact hn ((ms v).mpr (((ms u).mp hu).trans adj.reachable))
  have exists_b : ∃ b ∈ T, a ≠ b ∧ b ∈ S := by
    by_contra! nh; have single : S ∩ T = {a} := by
      ext v; simp only [Finset.mem_inter,Finset.mem_singleton]; constructor
      · rintro ⟨hs,ht⟩; by_contra ne; exact nh v ht (Ne.symm ne) hs
      · rintro rfl; exact ⟨(ms _).mpr .rfl,ha⟩
    have h := parity S; rw [nocut,single] at h; exact (by decide : ¬ (0 ≡ 1 [MOD 2])) (by simpa using h)
  obtain ⟨b,hb,ne,hbs⟩ := exists_b
  obtain ⟨w,wp⟩ := ((ms b).mp hbs).exists_isPath
  obtain ⟨es,hh,sub⟩ := lift_walk G w
  exact ⟨b,hb,ne,es.toFinset,sub,w.support,es,wp.support_nodup,by simp [List.head?_eq_some_head],by simp [List.getLast?_eq_some_getLast],hh,rfl⟩
end

private lemma put_back_path {V E : Type*} [DecidableEq V] [DecidableEq E]
    {T : Finset V} {J P : Finset E} {a b : V} (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) (sub : P ⊆ J)
    {Q : V → V → Finset E → Prop} (hp : Q a b P) (rest : IsPairedPathUnion (T \ {a,b}) (J \ P) Q) : IsPairedPathUnion T J Q := by
  classical
  let U := T \ {a,b}
  have mu (v) : v ∈ U ↔ v ∈ T ∧ v ≠ a ∧ v ≠ b := by simp [U,and_assoc]
  have rem : U.card + 2 = T.card := by have h := Finset.card_sdiff_add_card_eq_card (show {a,b} ⊆ T by intro v h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption); simpa [U,ne] using h
  let k := U.card / 2
  have size : T.card / 2 = k+1 := by dsimp [k]; omega
  change IsPairedPathUnion U (J \ P) Q at rest
  obtain ⟨l,r,f,ends,unique,qual,dj,un⟩ := rest
  let left : Fin (k+1) → V := Fin.cons a l; let right : Fin (k+1) → V := Fin.cons b r; let paths : Fin (k+1) → Finset E := Fin.cons P f
  unfold IsPairedPathUnion; rw [size]; refine ⟨left,right,paths,?_,?_,?_,?_,?_⟩
  · intro i; refine Fin.cases ⟨ha,hb,ne⟩ (fun j => ?_) i
    exact ⟨((mu _).mp (ends j).1).1,((mu _).mp (ends j).2.1).1,(ends j).2.2⟩
  · intro v hv; by_cases hit : a = v ∨ b = v
    · refine ⟨0,hit,fun j => ?_⟩; refine Fin.cases (fun _ => rfl) (fun i => ?_) j
      intro h; change l i = v ∨ r i = v at h
      have hn := (mu v).mp (h.elim (fun e => e ▸ (ends i).1) (fun e => e ▸ (ends i).2.1)); aesop
    · have hh : v ∈ U := (mu _).mpr ⟨hv,fun e => hit (.inl e.symm),fun e => hit (.inr e.symm)⟩
      obtain ⟨i,hi,uniq⟩ := unique v hh; refine ⟨i.succ,hi,fun j => ?_⟩
      refine Fin.cases (fun hj => (hit hj).elim) (fun t ht => congrArg Fin.succ (uniq t ht)) j
  · intro i; exact Fin.cases hp qual i
  · have dp (i) : Disjoint P (f i) := by apply Finset.disjoint_left.mpr; intro e hep hef; have hj : e ∈ J \ P := un ▸ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hef⟩; exact (Finset.mem_sdiff.mp hj).2 hep
    intro i; refine Fin.cases ?_ ?_ i
    · intro j; exact Fin.cases (fun ne => (ne rfl).elim) (fun j _ => dp j) j
    · intro i j; exact Fin.cases (fun _ => (dp i).symm) (fun j ne => dj (fun eq => ne (congrArg Fin.succ eq))) j
  · ext e; simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]; constructor
    · intro he; by_cases pp : e ∈ P
      · exact ⟨0,pp⟩
      · have hh := Finset.mem_sdiff.mpr ⟨he,pp⟩; rw [un] at hh; obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp hh; exact ⟨i.succ,hh⟩
    · rintro ⟨i,hi⟩; refine Fin.cases (fun h => sub h) (fun i h => ?_) i hi
      have hh : e ∈ J \ P := un ▸ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩; exact (Finset.mem_sdiff.mp hh).1

private lemma flip_of_subset {α : Type*} [DecidableEq α] (X Y : Finset α) (hs : Y ⊆ X) : X ∆ Y = X \ Y := by ext q; simp only [Finset.mem_symmDiff,Finset.mem_sdiff]; grind

private lemma split_joins {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : CombOpt.TJoin.Graph V E)
    (parity : ∀ T, Even T.card → ∀ J, G.IsTJoin T J → ∀ S, (J ∩ G.cut S).card ≡ (S ∩ T).card [MOD 2])
    (toggle : ∀ T T', Even T.card → Even T'.card → ∀ J J', G.IsTJoin T' J' → (G.IsTJoin T J ↔ G.IsTJoin (T ∆ T') (J ∆ J'))) (T : Finset V) (hT : Even T.card) (J : Finset E) (hJ : G.IsTJoin T J) (hmin : ∀ J' : Finset E, J' ⊂ J → ¬ G.IsTJoin T J') : IsPairedPathUnion T J G.IsSimplePath := by
  classical
  induction hind : T.card using Nat.strong_induction_on generalizing T J with | h k ih =>
    by_cases empty : T = ∅
    · subst T; have base : G.IsTJoin ∅ ∅ := by intro v; simp; rfl
      have eq : J = ∅ := by by_contra hn; exact hmin _ (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hn)) base
      subst J; unfold IsPairedPathUnion; rw [show (∅ : Finset V).card / 2 = 0 by simp]; refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,by simp,fun i => i.elim0,fun i => i.elim0,?_⟩; ext e; simp
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨b,hb,ne,P,sub,hp⟩ := find_path G ha (parity T hT J hJ)
      let B : Finset V := {a,b}; let U := T \ B; let R := J \ P
      have bs : B ⊆ T := by intro z hz; change z ∈ ({a,b} : Finset V) at hz; simp at hz; aesop
      have bc : B.card = 2 := by simp [B,ne]
      have be : Even B.card := bc ▸ (by decide : Even 2)
      have uc : U.card + 2 = T.card := bc ▸ Finset.card_sdiff_add_card_eq_card bs
      have ue : Even U.card := by obtain ⟨u,hu⟩ := hT; exact ⟨u-1,by omega⟩
      have hjp := path_join G ne hp
      have jr := (toggle T B hT be J P hjp).mp hJ; rw [flip_of_subset _ _ bs,flip_of_subset _ _ sub] at jr
      apply put_back_path ha hb ne sub hp; apply ih U.card (by omega) U ue R jr _ rfl
      intro K hk jk
      have dis : Disjoint K P := Finset.disjoint_left.mpr fun e he => (Finset.mem_sdiff.mp (hk.le he)).2
      have add := (toggle U B ue be K P hjp).mp jk; rw [Finset.symmDiff_eq_union dis] at add
      have uv : U ∆ B = T := by ext q; simp only [U,Finset.mem_symmDiff,Finset.mem_sdiff]; grind
      rw [uv] at add; apply hmin _ _ add
      apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨Finset.union_subset (fun e he => (Finset.mem_sdiff.mp (hk.le he)).1) sub,?_⟩
      intro he; apply hk.ne; ext e; constructor
      · exact fun h => hk.le h
      · intro h; have h' := Finset.mem_sdiff.mp h; have mem : e ∈ K ∪ P := he ▸ h'.1; exact (Finset.mem_union.mp mem).resolve_right h'.2

private lemma optimal_paths {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : CombOpt.TJoin.Graph V E)
    (parity : ∀ T, Even T.card → ∀ J, G.IsTJoin T J → ∀ S, (J ∩ G.cut S).card ≡ (S ∩ T).card [MOD 2])
    (toggle : ∀ T T', Even T.card → Even T'.card → ∀ J J', G.IsTJoin T' J' → (G.IsTJoin T J ↔ G.IsTJoin (T ∆ T') (J ∆ J')))
    (T : Finset V) (hT : Even T.card) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (hex : ∃ J, G.IsTJoin T J) :
    ∃ J : Finset E, G.IsTJoin T J ∧ (∀ J', G.IsTJoin T J' → ∑ e ∈ J, c e ≤ ∑ e ∈ J', c e) ∧ IsPairedPathUnion T J (G.IsShortestPath c) := by
  classical
  let cost (J : Finset E) := ∑ e ∈ J, c e
  let feasible := Finset.univ.filter (G.IsTJoin T)
  have mem (J) : J ∈ feasible ↔ G.IsTJoin T J := by simp [feasible]
  obtain ⟨I,hI,best⟩ := feasible.exists_min_image cost ⟨hex.choose,(mem _).mpr hex.choose_spec⟩
  let opt := feasible.filter (fun J => cost J = cost I)
  obtain ⟨J,hJ,card⟩ := opt.exists_min_image Finset.card ⟨I,Finset.mem_filter.mpr ⟨hI,rfl⟩⟩
  obtain ⟨jf,jeq⟩ := Finset.mem_filter.mp hJ
  have mincost (L) (hl : G.IsTJoin T L) : cost J ≤ cost L := jeq ▸ best L ((mem _).mpr hl)
  have mininc (L) (hs : L ⊂ J) (hl : G.IsTJoin T L) : False := by
    have hle : cost L ≤ cost J := Finset.sum_le_sum_of_subset_of_nonneg hs.le (fun e _ _ => hc e)
    have eq := le_antisymm hle (mincost L hl); have ge := card L (Finset.mem_filter.mpr ⟨(mem L).mpr hl,eq.trans jeq⟩); exact (Finset.card_lt_card hs).not_ge ge
  have join := (mem _).mp jf
  obtain ⟨a,b,P,ends,uniq,paths,dj,all⟩ := split_joins G parity toggle T hT J join mininc
  refine ⟨J,join,mincost,a,b,P,ends,uniq,?_,dj,all⟩; intro i; refine ⟨paths i,?_⟩; intro Q hQ
  let B : Finset V := {a i,b i}; let U := T \ B; let R := J \ P i
  have bs : B ⊆ T := by intro v hv; change v ∈ ({a i,b i} : Finset V) at hv; simp at hv; rcases hv with rfl|rfl; exact (ends i).1; exact (ends i).2.1
  have ps : P i ⊆ J := by intro e he; rw [all]; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩
  have bc : B.card = 2 := by simp [B,(ends i).2.2]
  have be : Even B.card := bc ▸ (by decide : Even 2)
  have uc : U.card + 2 = T.card := bc ▸ Finset.card_sdiff_add_card_eq_card bs
  have ue : Even U.card := by obtain ⟨k,hk⟩ := hT; exact ⟨k-1,by omega⟩
  have jr := (toggle T B hT be J (P i) (path_join G (ends i).2.2 (paths i))).mp join; rw [flip_of_subset _ _ bs,flip_of_subset _ _ ps] at jr
  have jq := (toggle U B ue be R Q (path_join G (ends i).2.2 hQ)).mp jr
  have uv : U ∆ B = T := by ext q; simp only [U,Finset.mem_symmDiff,Finset.mem_sdiff]; grind
  rw [uv] at jq; have low := mincost (R ∆ Q) jq
  have hsum : cost R + cost (P i) = cost J := Finset.sum_sdiff ps
  have sub : R ∆ Q ⊆ R ∪ Q := by intro e; simp only [Finset.mem_symmDiff,Finset.mem_union]; tauto
  have le : cost (R ∆ Q) ≤ cost (R ∪ Q) := Finset.sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => hc e)
  have sum : cost (R ∪ Q) + cost (R ∩ Q) = cost R + cost Q := Finset.sum_union_inter
  have zero : 0 ≤ cost (R ∩ Q) := Finset.sum_nonneg (fun e _ => hc e)
  change cost (P i) ≤ cost Q; linarith

theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : CombOpt.TJoin.Graph V E) (T : Finset V) (hT : Even T.card) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (hex : ∃ J : Finset E, G.IsTJoin T J) :
    ∃ J : Finset E, G.IsTJoin T J ∧
      (∀ J' : Finset E, G.IsTJoin T J' → ∑ e ∈ J, c e ≤ ∑ e ∈ J', c e) ∧
      IsPairedPathUnion T J (G.IsShortestPath c) := by
  exact optimal_paths G (CombOpt.TJoin.cut_parity G) (CombOpt.TJoin.proposition_5_24 G) T hT c hc hex
