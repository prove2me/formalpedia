-- Prove2me | solution 1 for DynApproxIdx.Main.deferred_recompression_coin_coupling
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T08:12:21.806571+00:00
-- url     : https://prove2.me/submissions/f17a7ae1-40c6-48f2-92c7-22c85bf552ae

import Definitions.hex_fb.hex_a9.Def_DynApproxIdx_Main_DeferredParseSides
open DynApproxIdx.Main.DeferredParseSides
open scoped ENNReal
private theorem uniformEquiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e=PMF.uniformOfFintype α := by
  classical
  ext x
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  have h (y : α) : x=e y ↔ e.symm x=y := by constructor <;> intro hy
                                            · simp [hy]
                                            · rw [←hy];simp
  simp [h]
private theorem uniformPair {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map (Prod.mk a))=PMF.uniformOfFintype (α×β) := by
  classical
  ext ⟨x,y⟩
  rw [PMF.bind_apply,PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  have inner (j : α) : ((PMF.uniformOfFintype β).map (Prod.mk j)) (x,y) = if x=j then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : x=j
    · subst j;simp [PMF.map_apply]
    · simp [PMF.map_apply,h]
  simp only [inner,PMF.uniformOfFintype_apply]
  simp [mul_ite]
private theorem paired {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α×β→γ) :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map fun b=>f (a,b))=(PMF.uniformOfFintype (α×β)).map f := by
  rw [←uniformPair,PMF.map_bind]
  congr 1;funext a;rw [PMF.map_comp];rfl
private theorem uniformFirst {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α→γ) :
    (PMF.uniformOfFintype (α×β)).map (fun v=>f v.1)=(PMF.uniformOfFintype α).map f := by
  rw [←paired];unfold PMF.map
  congr 1;funext a;exact PMF.bind_const (PMF.uniformOfFintype β) (PMF.pure (f a))
private theorem uniformSecond {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : β→γ) :
    (PMF.uniformOfFintype (α×β)).map (fun v=>f v.2)=(PMF.uniformOfFintype β).map f := by
  rw [←paired];exact PMF.bind_const (PMF.uniformOfFintype α) ((PMF.uniformOfFintype β).map f)
private theorem permuted {α γ : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (f : α→γ) :
    (PMF.uniformOfFintype α).map (fun a=>f (e a))=(PMF.uniformOfFintype α).map f := by
  change (PMF.uniformOfFintype α).map (f ∘ e)=_
  rw [←PMF.map_comp,uniformEquiv]
private theorem inspectStable {α : Type} (p : Plan α) (w u : World α)
    (same : ∀j∈(inspect w p).map Prod.fst,u j=w j) : inspect u p=inspect w p := by
  induction p with
  | stop=>rfl
  | ask k lo hi il ih=>
    have h : u k=w k:=same k (by simp [inspect])
    cases b : w k with
    | false=>
      simp only [inspect,h,b,Bool.false_eq_true,ite_false,List.cons.injEq,true_and]
      apply il;intro j hj;exact same _ (by simp [inspect,b,hj])
    | true=>
      simp only [inspect,h,b,ite_true,List.cons.injEq,true_and]
      apply ih;intro j hj;exact same _ (by simp [inspect,b,hj])
private theorem completedTrace {α : Type} [DecidableEq α] (p : Plan α) (w u : World α) :
    inspect (complete p w u) p=inspect w p := inspectStable p w _ (fun j hj=>by simp [complete,hj])
private theorem involution {α : Type} [DecidableEq α] (p : Plan α) (u : World α×World α) :
    exchange p (exchange p u)=u := by
  rcases u with ⟨w,z⟩
  ext1 <;> funext j <;> simp only [exchange,complete,completedTrace]
  all_goals by_cases h : j∈(inspect w p).map Prod.fst <;> simp [h]
private def exchangeEquiv {α : Type} [DecidableEq α] (p : Plan α) : (World α×World α) ≃ (World α×World α) :=
  ⟨exchange p,exchange p,involution p,involution p⟩
private theorem temporary : TemporaryQuerySpec := by
  intro α _ _ p q
  dsimp only
  let f : World α×World α→Transcript α×Transcript α:=fun v=>(inspect v.1 p,inspect v.1 q)
  calc
    _ = (PMF.uniformOfFintype (World α×World α)).map (fun v=>(inspect v.1 p,inspect (complete p v.1 v.2) q)) := paired _
    _ = (PMF.uniformOfFintype (World α×World α)).map (fun v=>f (exchangeEquiv p v)) := by
      congr 1;funext v;change _=(inspect (complete p v.1 v.2) p,_);rw [completedTrace];rfl
    _ = (PMF.uniformOfFintype (World α×World α)).map f:=permuted _ _
    _ = _ := uniformFirst (fun w : World α=>(inspect w p,inspect w q))
private def swapAt {α : Type} [DecidableEq α] (k : α) (p : Bool×World α) : Bool×World α :=
  (p.2 k,Function.update p.2 k p.1)
private theorem swapAtTwice {α : Type} [DecidableEq α] (k : α) (p : Bool×World α) : swapAt k (swapAt k p)=p := by
  rcases p with ⟨b,w⟩
  apply Prod.ext
  · simp [swapAt]
  · funext j;by_cases eq : j=k <;> simp [swapAt,Function.update_of_ne,eq]
private def coordinate {α : Type} [DecidableEq α] (k : α) : (Bool×World α) ≃ (Bool×World α) :=
  ⟨swapAt k,swapAt k,swapAtTwice k,swapAtTwice k⟩
private theorem freshCoordinate {α γ : Type} [Fintype α] [DecidableEq α] (c : Partial α) (k : α) (empty : c k=none) (F : Bool→World α→γ) :
    ((PMF.uniformOfFintype Bool).bind fun b=>(PMF.uniformOfFintype (World α)).map fun w=>F b (overlay (Function.update c k (some b)) w)) =
       (PMF.uniformOfFintype (World α)).map fun w=>F (w k) (overlay c w) := by
  let f : Bool×World α→γ:=fun p=>F p.1 (overlay (Function.update c k (some p.1)) p.2)
  calc
    _ = (PMF.uniformOfFintype (Bool×World α)).map f:=paired _
    _ = (PMF.uniformOfFintype (Bool×World α)).map (fun v=>f (coordinate k v)) := (permuted _ _).symm
    _ = (PMF.uniformOfFintype (Bool×World α)).map (fun v=>F (v.2 k) (overlay c v.2)) := by
      congr 1;funext v;change F (v.2 k) (overlay (Function.update c k (some (v.2 k))) (Function.update v.2 k v.1))=_
      congr 1;funext j;by_cases same : j=k <;> simp [overlay,Function.update_of_ne,same,empty]
    _ = _:=uniformSecond (fun w=>F (w k) (overlay c w))
private def answer {α} (k : α) (f t : Plan α) (b : Bool) (w : World α) :=
  (k,b)::(if b then inspect w t else inspect w f)
private theorem online : DeferredCoinsSpec := by
  intro α _ _ p
  induction p with
  | stop=>
    intro c n _
    change (coins n).map (Function.const _ [])=(PMF.uniformOfFintype (World α)).map (Function.const _ [])
    rw [PMF.map_const,PMF.map_const]
  | ask k lo hi il ih=>
    intro c n bound
    change 1+max (depth lo) (depth hi)≤n at bound
    cases empty : c k with
    | some b =>
      cases b with
      | false =>
        have step:=congrArg (fun q : PMF (Transcript α)=>q.map (List.cons (k,false))) (il c n (by omega))
        rw [PMF.map_comp,PMF.map_comp] at step
        simpa [execute,inspect,overlay,empty,Function.comp_def] using step
      | true =>
        have step:=congrArg (fun q : PMF (Transcript α)=>q.map (List.cons (k,true))) (ih c n (by omega))
        rw [PMF.map_comp,PMF.map_comp] at step
        simpa [execute,inspect,overlay,empty,Function.comp_def] using step
    | none =>
      cases n with
      | zero=>omega
      | succ n=>
        let U:=PMF.uniformOfFintype (World α)
        let coin:=PMF.uniformOfFintype Bool
        let current (b : Bool) : Partial α:=Function.update c k (some b)
        let tail (b : Bool) (rest : List Bool) : Transcript α:=(k,b)::(if b then execute hi (current b) rest else execute lo (current b) rest)
        calc
          _ = coin.bind (fun b=>(coins n).map (tail b)) := by
            rw [coins,PMF.map_bind]
            congr 1;funext b;rw [PMF.map_comp];congr 1;funext rest
            cases b <;>simp [execute,empty,tail,current]
          _ = coin.bind (fun b=>U.map (fun w=>answer k lo hi b (overlay (current b) w))) := by
            congr 1;funext b;cases b with
            | false=>
              have step:=congrArg (fun q : PMF (Transcript α)=>q.map (List.cons (k,false))) (il (current false) n (by omega))
              rw [PMF.map_comp,PMF.map_comp] at step
              simpa [tail,answer,Function.comp_def,U] using step
            | true=>
              have step:=congrArg (fun q : PMF (Transcript α)=>q.map (List.cons (k,true))) (ih (current true) n (by omega))
              rw [PMF.map_comp,PMF.map_comp] at step
              simpa [tail,answer,Function.comp_def,U] using step
          _ = U.map (fun w=>answer k lo hi (w k) (overlay c w)) := freshCoordinate c k empty _
          _ = _ := by congr 1;funext w;simp [answer,inspect,overlay,empty]

theorem solution : DeferredCoinsSpec ∧ TemporaryQuerySpec := by exact ⟨online,temporary⟩
