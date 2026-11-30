-- Prove2me | solution 1 for exact_one_model_counting_on_incidence_decompositions
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:35:18.817227+00:00
-- url     : https://prove2.me/submissions/456e37ad-d53d-4e47-b1ae-89faac584414

import Definitions.hex_26.hex_12.Def_B66P0902

open ExactOneTD
open scoped BigOperators

namespace ExactOneTD

variable {V C : Type} [DecidableEq V] [DecidableEq C]

private theorem mem_hist {F : Frame V C} {X : Finset V} :
    X ∈ histories F ↔ X ⊆ F.vars ∧ audit F X := by
  classical
  unfold histories
  constructor
  · intro h
    exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1,h.2⟩

private theorem mem_bucket {F : Frame V C} {X : Finset V} {s : State V C} :
    X ∈ bucket F s ↔ X ∈ histories F ∧ state F X=s := by
  unfold bucket
  exact Finset.mem_filter

private theorem state_mem (F : Frame V C) (X : Finset V) : state F X ∈ states F :=
  Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (fun _ h => (Finset.mem_inter.mp h).1),
    Finset.mem_powerset.mpr (fun _ h => (Finset.mem_filter.mp h).1)⟩

private theorem grouped {A B : Type} [DecidableEq B] (S : Finset A) (T : Finset B)
    (k : A → B) (h : ∀ x ∈ S,k x ∈ T) (p : B → Prop) [DecidablePred p] :
    (∑ t ∈ T,if p t then (S.filter fun x => k x=t).card else 0) =
      (S.filter fun x => p (k x)).card := by
  classical
  calc
    _ = ∑ t ∈ T,∑ x ∈ S with k x=t, if p (k x) then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = ∑ _x ∈ S with k _x=t, if p t then (1:ℕ) else 0 := by
          by_cases hp : p t <;> simp [hp]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by
      rw [Finset.sum_fiberwise_of_maps_to h,Finset.card_filter]

private theorem push_exact (F : Frame V C) (t : State V C → Option (State V C)) (s : State V C) :
    push F t s = ((histories F).filter fun X => t (state F X)=some s).card :=
  grouped (histories F) (states F) (state F) (fun X _ => state_mem F X) (fun u => t u=some s)

private theorem pushBuckets (F G : Frame V C) (t : State V C → Option (State V C))
    (H : ∀ X s, X ∈ bucket G s ↔ X ∈ histories F ∧ t (state F X)=some s) (s : State V C) :
    table G s = push F t s := by
  rw [push_exact,table]
  congr 1
  ext X
  have M : X ∈ (histories F).filter (fun Y => t (state F Y)=some s) ↔
      X ∈ histories F ∧ t (state F X)=some s := Finset.mem_filter
  exact (H X s).trans M.symm

private theorem used_zero (F : Frame V C) (W : usable F) (X : Finset V)
    (c : C) (h : c ∉ F.pending) (h' : c ∉ F.closed) : used F X c=0 := by
  unfold used
  apply Finset.sum_eq_zero
  intro e he
  have dif : e.2≠c := fun eq => ( (W.2.2 e he).2.elim (fun H => h (eq ▸ H)) (fun H => h' (eq ▸ H)) )
  simp [dif]

private theorem restrict_used (F : Frame V C) (W : usable F) {X Y : Finset V}
    (H : ∀ v∈F.vars, v∈X ↔ v∈Y) (c : C) : used F X c=used F Y c := by
  unfold used
  apply Finset.sum_congr rfl
  intro e he
  have eq := H e.1 (W.2.2 e he).1
  by_cases h : e.2=c
  · simp [h,eq]
  · simp [h]

private theorem forgetV (F : Frame V C) (v : V) (s : State V C) :
    table (forgetVar F v) s=push F (fun t => some (t.1.erase v,t.2)) s := by
  apply pushBuckets
  intro X t
  have q : state (forgetVar F v) X=((state F X).1.erase v,(state F X).2) := by
    refine Prod.ext ?_ rfl
    ext w
    change (w∈F.active.erase v ∩ X) ↔ w∈(F.active∩X).erase v
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  rw [mem_bucket,q]
  change X ∈ histories F ∧ _ = t ↔ X ∈ histories F ∧ _ = _
  simp

private theorem introduceC (F : Frame V C) (W : usable F) (c : C)
    (fresh : c∉F.pending) (fresh' : c∉F.closed) (s : State V C) :
    table (introduceCon F c) s=push F some s := by
  apply pushBuckets
  intro X t
  have z := used_zero F W X c fresh fresh'
  have auditEq : audit (introduceCon F c) X ↔ audit F X := by
    change ((∀ d∈F.closed,used F X d=1) ∧ ∀ d∈insert c F.pending,used F X d≤1) ↔ audit F X
    unfold audit
    simp [z]
  have stateEq : state (introduceCon F c) X = state F X := by
    refine Prod.ext rfl ?_
    ext d
    change d∈(insert c F.pending).filter (fun i => used F X i=1) ↔
      d∈F.pending.filter (fun i => used F X i=1)
    by_cases E : d=c
    · subst d
      simp [z]
    · simp [E]
  rw [mem_bucket,stateEq]
  simp only [mem_hist,Option.some.injEq]
  change ((X⊆F.vars ∧ audit (introduceCon F c) X) ∧ state F X=t) ↔
    ((X⊆F.vars ∧ audit F X) ∧ state F X=t)
  rw [auditEq]

private theorem forgetC (F : Frame V C) (c : C) (hc : c ∈ F.pending) (s : State V C) :
    table (forgetCon F c) s=push F (forgetConState c) s := by
  apply pushBuckets
  intro X t
  have stateEq : state (forgetCon F c) X = ((state F X).1,(state F X).2.erase c) := by
    refine Prod.ext rfl ?_
    ext d
    change d∈(F.pending.erase c).filter (fun i => used F X i=1) ↔
      d∈(F.pending.filter (fun i => used F X i=1)).erase c
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  have auditEq : audit (forgetCon F c) X ↔ audit F X ∧ used F X c=1 := by
    change ((∀ d ∈ insert c F.closed, used F X d=1) ∧
      (∀ d ∈ F.pending.erase c, used F X d≤1)) ↔ _
    simp only [Finset.forall_mem_insert,Finset.mem_erase,audit]
    constructor
    · rintro ⟨⟨e,hclosed⟩,hp⟩
      exact ⟨⟨hclosed,fun d hd => if he : d=c then he ▸ (e.le) else hp d ⟨he,hd⟩⟩,e⟩
    · rintro ⟨⟨hclosed,hp⟩,e⟩
      exact ⟨⟨e,hclosed⟩,fun d hd => hp d hd.2⟩
  have cmd : forgetConState c (state F X) =
      if used F X c=1 then some (state (forgetCon F c) X) else none := by
    unfold forgetConState
    have E : c ∈ (state F X).2 ↔ used F X c=1 := by
      change c∈F.pending.filter (fun i => used F X i=1) ↔ _
      simp [hc]
    simp only [E,← stateEq]
  rw [mem_bucket,cmd]
  simp only [mem_hist]
  change ((X⊆F.vars ∧ audit (forgetCon F c) X) ∧ state (forgetCon F c) X=t) ↔
    (X⊆F.vars ∧ audit F X) ∧ (if used F X c=1 then some (state (forgetCon F c) X) else none)=some t
  rw [auditEq]
  by_cases h : used F X c=1 <;> simp [h] <;> tauto

private theorem used_insert (F : Frame V C) (v : V) (c : C) (fresh : (v,c)∉F.edges)
    (X : Finset V) (d : C) :
    used (introduceEdge F v c) X d=used F X d + if c=d ∧ v∈X then 1 else 0 := by
  unfold used
  change (∑ e ∈ insert (v,c) F.edges, if e.2=d ∧ e.1∈X then 1 else 0) = _
  rw [Finset.sum_insert fresh]
  exact Nat.add_comm _ _

private theorem edgeV (F : Frame V C) (W : usable F) (v : V) (c : C)
    (hv : v∈F.active) (hc : c∈F.pending) (fresh : (v,c)∉F.edges) (s : State V C) :
    table (introduceEdge F v c) s=push F (edgeState v c) s := by
  apply pushBuckets
  intro X t
  let G := introduceEdge F v c
  have u (d : C) := used_insert F v c fresh X d
  have hbit : v∈(state F X).1 ↔ v∈X := by
    change v∈F.active∩X ↔ _
    simp [hv]
  have cbit : c∈(state F X).2 ↔ used F X c=1 := by
    change c∈F.pending.filter (fun d => used F X d=1) ↔ _
    simp [hc]
  have hSame (h : ¬v∈X) (d : C) : used G X d=used F X d := by simpa [h] using u d
  have hSame' (d : C) (h : c≠d) : used G X d=used F X d := by simpa [h] using u d
  have eqClosed (d : C) (h : d∈F.closed) : used G X d=used F X d :=
    hSame' _ (fun eq => Finset.disjoint_left.mp W.2.1 hc (eq ▸ h))
  rw [mem_bucket]
  by_cases h : v∈X
  · have ud : used G X c=used F X c+1 := by simpa [h] using u c
    have auditEq : audit G X ↔ audit F X ∧ used F X c=0 := by
      change ((∀ d∈F.closed,used G X d=1) ∧ (∀ d∈F.pending,used G X d≤1)) ↔ _
      constructor
      · rintro ⟨cl,pe⟩
        have e := pe c hc
        rw [ud] at e
        exact ⟨⟨fun d hd => eqClosed d hd ▸ cl d hd,fun d hd => by
          by_cases D : c=d
          · subst d; omega
          · exact hSame' d D ▸ pe d hd⟩,by omega⟩
      · rintro ⟨⟨cl,pe⟩,e⟩
        refine ⟨fun d hd => (eqClosed d hd).trans (cl d hd),fun d hd => ?_⟩
        by_cases D : c=d
        · subst d; omega
        · exact (hSame' d D).trans_le (pe d hd)
    have stateEq (e : used F X c=0) : state G X=((state F X).1,insert c (state F X).2) := by
      refine Prod.ext rfl ?_
      ext d
      change d∈F.pending.filter (fun j => used G X j=1) ↔
        d∈insert c (F.pending.filter (fun j => used F X j=1))
      by_cases D : c=d
      · subst d; simp [hc,ud,e]
      · simp [show d≠c from fun eq => D eq.symm,hSame' d D]
    change (X∈histories G ∧ state G X=t) ↔ X∈histories F ∧ edgeState v c (state F X)=some t
    simp only [mem_hist,auditEq,show G.vars=F.vars from rfl,edgeState,hbit,if_pos h,cbit]
    constructor
    · rintro ⟨⟨s₀,ok,e⟩,st⟩
      exact ⟨⟨s₀,ok⟩,by simp [e,← stateEq e,st]⟩
    · rintro ⟨⟨s₀,ok⟩,st⟩
      by_cases q : used F X c=1
      · simp [q] at st
      · have le := ok.2 c hc
        have e : used F X c=0 := by omega
        exact ⟨⟨s₀,ok,e⟩,by simpa [q,stateEq e] using st⟩
  · have auditEq : audit G X ↔ audit F X := by
      change ((∀ d∈F.closed,used G X d=1) ∧ (∀ d∈F.pending,used G X d≤1)) ↔ _
      simp only [hSame h,audit]
    have stateEq : state G X=state F X := by
      refine Prod.ext rfl ?_
      change F.pending.filter (fun d => used G X d=1)=F.pending.filter (fun d => used F X d=1)
      simp only [hSame h]
    change (X∈histories G ∧ state G X=t) ↔ X∈histories F ∧ edgeState v c (state F X)=some t
    simp only [mem_hist,auditEq,show G.vars=F.vars from rfl,stateEq,edgeState,hbit,if_neg h,Option.some.injEq]

private theorem v_effect (F : Frame V C) (W : usable F) (v : V)
    (fresh : v∉F.vars) (X : Finset V) (hX : v∉X) (b : Bool) :
    (addBit v b X∈histories (introduceVar F v) ↔ X∈histories F) ∧
      state (introduceVar F v) (addBit v b X)=
        (addBit v b (state F X).1,(state F X).2) := by
  have h (d : C) : used (introduceVar F v) (addBit v b X) d=used F X d := by
    change used F (addBit v b X) d=used F X d
    apply restrict_used F W _ d
    intro w hw
    have ne : w≠v := fun e => fresh (e ▸ hw)
    cases b <;> simp [addBit,ne]
  have hn : v∉F.active := fun v_in => fresh (W.1 v_in)
  constructor
  · simp only [mem_hist,audit,show (introduceVar F v).vars=insert v F.vars from rfl,
      show (introduceVar F v).closed=F.closed from rfl,
      show (introduceVar F v).pending=F.pending from rfl,h]
    have H : addBit v b X ⊆ insert v F.vars ↔ X ⊆ F.vars := by
      constructor
      · intro A w hw
        have ne : w≠v := fun e => hX (e ▸ hw)
        have wx : w∈addBit v b X := by cases b <;> simp [addBit,hw]
        exact (Finset.mem_insert.mp (A wx)).resolve_left ne
      · intro A w hw
        cases b
        · exact Finset.mem_insert_of_mem (A hw)
        · rcases Finset.mem_insert.mp hw with eq | old
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · exact Finset.mem_insert_of_mem (A old)
    rw [H]
  · apply Prod.ext
    · ext w
      by_cases eq : w=v
      · subst w
        cases b <;> simp [state,introduceVar,addBit,hn,hX]
      · cases b <;> simp [state,introduceVar,addBit,eq]
    · change F.pending.filter (fun c => used (introduceVar F v) (addBit v b X) c=1)=_
      simp only [h,state]

private theorem introduceV (F : Frame V C) (W : usable F) (v : V)
    (fresh : v∉F.vars) (s : State V C) : table (introduceVar F v) s=spawn F v s := by
  let P := ((Finset.univ : Finset Bool) ×ˢ histories F).filter fun p =>
    (addBit v p.1 (state F p.2).1,(state F p.2).2)=s
  have p_mem (p : Bool × Finset V) : p∈P ↔
      p.2∈histories F ∧ (addBit v p.1 (state F p.2).1,(state F p.2).2)=s := by
    unfold P
    exact ⟨fun h => ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).2,(Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,h.1⟩,h.2⟩⟩
  have Pcount : P.card=spawn F v s := by
    unfold P spawn spawnValues
    change _ = ∑ b : Bool, push F (fun u => some (addBit v b u.1,u.2)) s
    rw [Finset.card_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro b _
    rw [push_exact,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro X _
    simp only [Option.some.injEq]
  rw [← Pcount,table]
  symm
  apply Finset.card_bij (fun p _ => addBit v p.1 p.2)
  · intro p hp
    obtain ⟨hx,hs⟩ := (p_mem p).1 hp
    have E := v_effect F W v fresh p.2 (fun hv => fresh ((mem_hist.mp hx).1 hv)) p.1
    exact mem_bucket.mpr ⟨E.1.mpr hx,E.2.trans hs⟩
  · intro a ha b hb h
    have na : v∉a.2 := fun hv => fresh ((mem_hist.mp ((p_mem a).1 ha).1).1 hv)
    have nb : v∉b.2 := fun hv => fresh ((mem_hist.mp ((p_mem b).1 hb).1).1 hv)
    have bit (p : Bool × Finset V) (hn : v∉p.2) : (v∈addBit v p.1 p.2) ↔ p.1=true := by
      cases p.1 <;> simp [addBit,hn]
    have bits : a.1=b.1 := by
      have c := (bit a na).symm.trans ((congrArg (fun X => v∈X) h).to_iff.trans (bit b nb))
      exact Bool.eq_iff_iff.mpr c
    have erase (p : Bool × Finset V) (hn : v∉p.2) : (addBit v p.1 p.2).erase v=p.2 := by
      cases p.1 <;> simp [addBit,hn]
    exact Prod.ext bits ((erase a na).symm.trans ((congrArg (fun X => X.erase v) h).trans (erase b nb)))
  · intro Y hy
    let X := Y.erase v
    let b := decide (v∈Y)
    have hx : v∉X := by simp [X]
    have eq : addBit v b X=Y := by
      unfold b X
      by_cases h : v∈Y
      · simp [addBit,h]
      · simp [addBit,h,Finset.erase_eq_of_notMem h]
    have E := v_effect F W v fresh X hx b
    have hY := mem_bucket.mp hy
    rw [← eq] at hY
    exact ⟨(b,X),(p_mem _).2 ⟨E.1.mp hY.1,E.2.symm.trans hY.2⟩,eq⟩

private theorem merge_exact (L R : Frame V C) (s : State V C) :
    merge L R s = ((histories L ×ˢ histories R).filter fun p =>
      joinState (state L p.1) (state R p.2)=some s).card := by
  let T := states L ×ˢ states R
  let H := histories L ×ˢ histories R
  let k := fun p : Finset V × Finset V => (state L p.1,state R p.2)
  have valid : ∀ p∈H,k p∈T := fun p _ => Finset.mem_product.mpr ⟨state_mem L p.1,state_mem R p.2⟩
  have fibers (t : State V C × State V C) : (H.filter fun p => k p=t) = bucket L t.1 ×ˢ bucket R t.2 := by
    ext p
    unfold H k
    have l := Finset.mem_filter (s:=histories L ×ˢ histories R) (a:=p)
      (p:=fun p => (state L p.1,state R p.2)=t)
    rw [l,Finset.mem_product,Finset.mem_product,mem_bucket,mem_bucket]
    constructor
    · rintro ⟨⟨hL,hR⟩,h⟩
      exact ⟨⟨hL,congrArg Prod.fst h⟩,⟨hR,congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨hL,eL⟩,⟨hR,eR⟩⟩
      exact ⟨⟨hL,hR⟩,Prod.ext eL eR⟩
  have G := grouped H T k valid (fun t => joinState t.1 t.2=some s)
  simp only [fibers,Finset.card_product] at G
  rw [show T=states L ×ˢ states R from rfl,Finset.sum_product] at G
  exact G

private theorem merge_audit (L R : Frame V C) (l : usable L) (r : usable R) (j : joinable L R)
    (X : Finset V) :
    audit (join L R) X ↔ audit L (X∩L.vars) ∧ audit R (X∩R.vars) ∧
      Disjoint (state L (X∩L.vars)).2 (state R (X∩R.vars)).2 := by
  obtain ⟨bag,pending,meet,closed,edges⟩ := j
  let A := X∩L.vars
  let B := X∩R.vars
  have uL (d : C) : used L X d=used L A d :=
    restrict_used L l (fun v hv => by simp [A,hv]) d
  have uR (d : C) : used R X d=used R B d :=
    restrict_used R r (fun v hv => by simp [B,hv]) d
  have u (d : C) : used (join L R) X d=used L A d + used R B d := by
    rw [←uL,←uR]
    unfold used
    exact Finset.sum_union edges
  have zR (d : C) (hd : d∈L.closed) : used R B d=0 :=
    used_zero R r B d (fun p => Finset.disjoint_left.mp l.2.1 (pending ▸ p) hd)
      (Finset.disjoint_left.mp closed hd)
  have zL (d : C) (hd : d∈R.closed) : used L A d=0 :=
    used_zero L l A d (fun p => Finset.disjoint_left.mp r.2.1 (pending ▸ p) hd)
      (fun p => Finset.disjoint_left.mp closed p hd)
  have a (d : C) : d∈(state L A).2 ↔ d∈L.pending ∧ used L A d=1 := Finset.mem_filter
  have b (d : C) : d∈(state R B).2 ↔ d∈R.pending ∧ used R B d=1 := Finset.mem_filter
  change ((∀ d∈L.closed∪R.closed,used (join L R) X d=1) ∧
    (∀ d∈L.pending,used (join L R) X d≤1)) ↔ audit L A ∧ audit R B ∧ _
  simp only [u,audit,Finset.disjoint_left]
  constructor
  · rintro ⟨cl,pe⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro d hd; simpa [zR d hd] using cl d (Finset.mem_union_left _ hd)
    · intro d hd; have H := pe d hd; omega
    · intro d hd; simpa [zL d hd] using cl d (Finset.mem_union_right _ hd)
    · intro d hd; have H := pe d (pending ▸ hd); omega
    · intro d hL hR
      obtain ⟨pd,ha⟩ := (a d).1 hL
      have hb := ((b d).1 hR).2
      have H := pe d pd
      omega
  · rintro ⟨⟨cl,pl⟩,⟨cr,pr⟩,dis⟩
    constructor
    · intro d hd
      rcases Finset.mem_union.mp hd with h | h
      · simp [cl d h,zR d h]
      · simp [cr d h,zL d h]
    · intro d hd
      have H := pl d hd
      have H' := pr d (pending ▸ hd)
      have J : ¬ (used L A d=1 ∧ used R B d=1) := fun ⟨x,y⟩ =>
        dis ((a d).2 ⟨hd,x⟩) ((b d).2 ⟨pending ▸ hd,y⟩)
      omega

private theorem merge_state (L R : Frame V C) (l : usable L) (r : usable R) (j : joinable L R)
    (X : Finset V) (ok : audit (join L R) X) :
    joinState (state L (X∩L.vars)) (state R (X∩R.vars))=some (state (join L R) X) := by
  let A := X∩L.vars
  let B := X∩R.vars
  have Ls : (state L A).1=L.active∩X := by
    ext v
    simp only [state,A,Finset.mem_inter]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,l.1 h.1⟩⟩
  have Rs : (state R B).1=L.active∩X := by
    ext v
    simp only [state,B,Finset.mem_inter,j.1]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,r.1 h.1⟩⟩
  have J := (merge_audit L R l r j X).mp ok
  change joinState (state L A) (state R B)=some _
  unfold joinState
  rw [if_pos ⟨Ls.trans Rs.symm,J.2.2⟩]
  congr 1
  apply Prod.ext Ls
  ext c
  let N := join L R
  have u : used N X c=used L A c + used R B c := by
    have U₁ : used L X c=used L A c := restrict_used L l (fun v hv => by simp [A,hv]) c
    have U₂ : used R X c=used R B c := restrict_used R r (fun v hv => by simp [B,hv]) c
    rw [← U₁,← U₂]
    unfold N used
    exact Finset.sum_union j.2.2.2.2
  change c∈(L.pending.filter fun d => used L A d=1) ∪ (R.pending.filter fun d => used R B d=1)
    ↔ c∈L.pending.filter (fun d => used N X d=1)
  simp only [Finset.mem_union,Finset.mem_filter,← j.2.1,u]
  by_cases h : c∈L.pending
  · have h' : c∈N.pending := h
    have v := ok.2 c h'
    rw [u] at v
    simp only [h,true_and]
    omega
  · simp [h]

private theorem joined (L R : Frame V C) (l : usable L) (r : usable R) (j : joinable L R)
    (s : State V C) : table (join L R) s=merge L R s := by
  rw [merge_exact,table]
  apply Finset.card_bij (fun X _ => (X∩L.vars,X∩R.vars))
  · intro X hx
    obtain ⟨hm,hs⟩ := mem_bucket.mp hx
    obtain ⟨sub,ok⟩ := mem_hist.mp hm
    obtain ⟨al,ar,_⟩ := (merge_audit L R l r j X).mp ok
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_hist.mpr ⟨fun _ h => (Finset.mem_inter.mp h).2,al⟩,
       mem_hist.mpr ⟨fun _ h => (Finset.mem_inter.mp h).2,ar⟩⟩,
      (merge_state L R l r j X ok).trans (congrArg some hs)⟩
  · intro X hx Y hy e
    have hx' := (mem_hist.mp (mem_bucket.mp hx).1).1
    have hy' := (mem_hist.mp (mem_bucket.mp hy).1).1
    have eq (Z : Finset V) (hz : Z ⊆ (join L R).vars) : (Z∩L.vars)∪(Z∩R.vars)=Z := by
      ext v
      simp only [Finset.mem_union,Finset.mem_inter]
      exact ⟨fun H => H.elim And.left And.left,fun hv => (Finset.mem_union.mp (hz hv)).elim
        (fun hl => Or.inl ⟨hv,hl⟩) (fun hr => Or.inr ⟨hv,hr⟩)⟩
    exact (eq X hx').symm.trans ((congrArg (fun p : Finset V × Finset V => p.1∪p.2) e).trans (eq Y hy'))
  · intro p hp
    obtain ⟨hs,H⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hs
    obtain ⟨sl,al⟩ := mem_hist.mp hl
    obtain ⟨sr,ar⟩ := mem_hist.mp hr
    have D : (state L p.1).1=(state R p.2).1 ∧ Disjoint (state L p.1).2 (state R p.2).2 := by
      by_contra h
      simp [joinState,h] at H
    let X := p.1∪p.2
    have XL : X∩L.vars=p.1 := by
      ext v
      simp only [X,Finset.mem_inter,Finset.mem_union]
      refine ⟨fun ⟨h,hv⟩ => h.elim id (fun hR => ?_),fun h => ⟨Or.inl h,sl h⟩⟩
      have ha : v∈L.active := j.2.2.1 ▸ Finset.mem_inter.mpr ⟨hv,sr hR⟩
      have hb : v∈R.active := j.1 ▸ ha
      have m : v∈(state R p.2).1 := Finset.mem_inter.mpr ⟨hb,hR⟩
      have m' : v∈(state L p.1).1 := D.1.symm ▸ m
      exact (Finset.mem_inter.mp m').2
    have XR : X∩R.vars=p.2 := by
      ext v
      simp only [X,Finset.mem_inter,Finset.mem_union]
      refine ⟨fun ⟨h,hv⟩ => h.elim (fun hL => ?_) id,fun h => ⟨Or.inr h,sr h⟩⟩
      have ha : v∈L.active := j.2.2.1 ▸ Finset.mem_inter.mpr ⟨sl hL,hv⟩
      have m : v∈(state L p.1).1 := Finset.mem_inter.mpr ⟨ha,hL⟩
      have m' : v∈(state R p.2).1 := D.1 ▸ m
      exact (Finset.mem_inter.mp m').2
    have q : audit (join L R) X := (merge_audit L R l r j X).mpr (by rw [XL,XR]; exact ⟨al,ar,D.2⟩)
    have e := merge_state L R l r j X q
    rw [XL,XR,H] at e
    have sx : X ⊆ (join L R).vars := by
      intro v hv
      exact (Finset.mem_union.mp hv).elim (fun h=>Finset.mem_union_left _ (sl h))
        (fun h=>Finset.mem_union_right _ (sr h))
    exact ⟨X,mem_bucket.mpr ⟨mem_hist.mpr ⟨sx,q⟩,(Option.some.inj e).symm⟩,Prod.ext XL XR⟩

private theorem finalCount (D : Finset V) (G : Finset C) (E : Finset (V × C)) :
    table (⟨D,∅,∅,G,E⟩ : Frame V C) (∅,∅)=(fullModels D G E).card := by
  unfold table bucket fullModels
  congr 1
  apply Finset.filter_true_of_mem
  intro X _
  simp [state]

private theorem emptyCount (s : State V C) : table empty s=if s=(∅,∅) then 1 else 0 := by
  have h : histories (empty : Frame V C)={∅} := by
    ext X
    simp [mem_hist,audit,empty]
  unfold table bucket
  rw [h]
  have E (X : Finset V) : state (empty : Frame V C) X=(∅,∅) := by
    apply Prod.ext
    · exact Finset.empty_inter X
    · exact Finset.filter_empty _
  simp only [E]
  by_cases e : s=(∅,∅)
  · subst s
    simp
  · have ne : (∅,∅)≠s := fun eq => e eq.symm
    simp [e,ne]

private theorem stateCount (F : Frame V C) : (states F).card=2^(F.active.card+F.pending.card) := by
  rw [states,Finset.card_product,Finset.card_powerset,Finset.card_powerset,pow_add]

private theorem pairCount (L R : Frame V C) (W : ℕ)
    (l : L.active.card+L.pending.card≤W) (r : R.active.card+R.pending.card≤W) :
    ((states L) ×ˢ (states R)).card≤4^W := by
  rw [Finset.card_product,stateCount,stateCount,show (4:ℕ)=2*2 from rfl,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) (Nat.pow_le_pow_right (by decide) r)

private theorem compute_exact {F : Frame V C} (T : Nice F) :
    ∀ s, compute T s=table F s := by
  induction T with
  | leaf => intro s; exact (emptyCount s).symm
  | @newVar F T v w h ih =>
    intro s
    simp only [compute,funext ih]
    exact (introduceV F w v h s).symm
  | @dropVar F T v ih =>
    intro s
    simp only [compute,funext ih]
    exact (forgetV F v s).symm
  | @newCon F T c w h h' ih =>
    intro s
    simp only [compute,funext ih]
    exact (introduceC F w c h h' s).symm
  | @dropCon F T c h ih =>
    intro s
    simp only [compute,funext ih]
    exact (forgetC F c h s).symm
  | @newEdge F T v c w hv hc h ih =>
    intro s
    simp only [compute,funext ih]
    exact (edgeV F w v c hv hc h s).symm
  | @combine L R T U l r j ihL ihR =>
    intro s
    simp only [compute,funext ihL,funext ihR]
    exact (joined L R l r j s).symm

end ExactOneTD

theorem solution {V C : Type} [DecidableEq V] [DecidableEq C] :
    (∀ (F : Frame V C) (T : Nice F) (s : State V C), compute T s=table F s) ∧
    (∀ (D : Finset V) (G : Finset C) (E : Finset (V × C))
      (T : Nice (⟨D,∅,∅,G,E⟩ : Frame V C)), compute T (∅,∅)=(fullModels D G E).card) ∧
    (∀ F : Frame V C, (states F).card=2^(F.active.card+F.pending.card)) ∧
    (∀ (L R : Frame V C) (W : ℕ), L.active.card+L.pending.card≤W →
      R.active.card+R.pending.card≤W → ((states L) ×ˢ (states R)).card≤4^W) := by
  exact ⟨fun _ T s => compute_exact T s,
    fun D G E T => (compute_exact T _).trans (finalCount D G E),stateCount,pairCount⟩
