-- Prove2me | solution 1 for DynApproxIdx.Main.transient_parse_cache_lifetime_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T12:02:54.531652+00:00
-- url     : https://prove2.me/submissions/bbb63fdf-77b8-4f10-b503-8507b40f8139

import Definitions.hex_3e.hex_c5.Def_DynApproxIdx_Main_TransientParseLifetime
import Theorems.hex_37.hex_be.Thm_DynApproxIdx_Main_physical_fixed_workload_parse_depth
import Theorems.hex_a3.hex_71.Thm_DynApproxIdx_Main_physical_recompression_transcript_law
import Theorems.hex_af.hex_3f.Thm_DynApproxIdx_Main_deferred_recompression_coin_coupling
import Theorems.hex_20.hex_ed.Thm_DynApproxIdx_Main_chronological_shared_parse_workload
open DynApproxIdx.Main DynApproxIdx.Main.DeferredParseSides DynApproxIdx.Main.OnlineParseTranscript DynApproxIdx.Main.ForestPartitionTape DynApproxIdx.Main.TransientParseLifetime
open scoped ENNReal
private theorem bindEval {α β γ} (p : Reads α β) (f : β→Reads α γ) (env : World α) :
    (p.bind f).eval env=(f (p.eval env)).eval env := by
  induction p with
  | ret x=>rfl
  | ask k lo hi a b=>cases h:env k <;>simp [Reads.bind,Reads.eval,h,a,b]
private theorem finishInspect {α β} (p : Reads α β) (env : World α) :
    p.finish (inspect env p.plan)=p.eval env := by
  induction p with
  | ret x=>rfl
  | ask k lo hi a b=>cases h:env k <;>simp [Reads.plan,inspect,Reads.finish,Reads.eval,h,a,b]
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
private theorem uniformAcross {α β:Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e:α≃β):
    (PMF.uniformOfFintype α).map e=PMF.uniformOfFintype β:=by
  classical
  ext x
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  have h (y:α):x=e y ↔ e.symm x=y:=by
    constructor
    · intro he;simp [he]
    · intro he;rw [←he];simp
  simp [h,Fintype.card_congr e]
private def seen {α : Type} [DecidableEq α] (p : Plan α) (w : World α) := ((inspect w p).map Prod.fst).toFinset
private def append {α : Type} : Plan α→Plan α→Plan α
  | .stop,q=>q
  | .ask k p0 p1,q=>.ask k (append p0 q) (append p1 q)
private theorem seenAppend {α : Type} [DecidableEq α] (p q : Plan α) (w : World α) :
    seen (append p q) w=seen p w∪seen q w := by
  induction p with
  | stop=>simp [seen,append,inspect]
  | ask k lo hi a b=>
    cases h:w k <;>simp [seen,append,inspect,h] at * <;>simp [*]
private theorem visitEval {α κ β : Type} [DecidableEq α] (label : α→κ) (p : Reads α β) (e : World κ) :
    (visit label p).eval e = (p.eval (e ∘ label),seen p.plan (e ∘ label)) := by
  induction p with
  | ret x=>simp [visit,Reads.eval,seen,Reads.plan,inspect]
  | ask k lo hi a b=>
    cases h:e (label k) <;>simp [visit,Reads.eval,Reads.plan,seen,inspect,bindEval,Function.comp_def,h] at * <;>simp [*]

private abbrev Wide (ι α : Type) := World (Option ι × α)
private def permLane {ι α : Type} (e : Wide ι α) : World α := fun k=>e (none,k)
private def tmpLane {ι α : Type} (j : ι) (e : Wide ι α) : World α := fun k=>e (some j,k)
private def lanes (ι α : Type) : Wide ι α ≃ World α × (ι→World α) :=
  (Equiv.curry (Option ι) α Bool).trans Equiv.piOptionEquivProd
private theorem firstLane {ι α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (F : World α→γ) :
    (PMF.uniformOfFintype (Wide ι α)).map (fun e=>F (permLane e))=(PMF.uniformOfFintype (World α)).map F := by
  let e:=lanes ι α
  change (PMF.uniformOfFintype (Wide ι α)).map ((fun p : World α × (ι→World α)=>F p.1) ∘ e)=_
  rw [←PMF.map_comp,uniformAcross e,uniformFirst]
private theorem twoLanes {ι α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (j : ι) (F : World α×World α→γ) :
    (PMF.uniformOfFintype (Wide ι α)).map (fun e=>F (permLane e,tmpLane j e))=(PMF.uniformOfFintype (World α×World α)).map F := by
  let e:Wide ι α ≃ (World α×World α)×({i : ι // i≠j}→World α):=
    ((lanes ι α).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt j (World α)))).trans (Equiv.prodAssoc ..).symm
  change (PMF.uniformOfFintype (Wide ι α)).map ((fun v : (World α×World α)×({i : ι // i≠j}→World α)=>F v.1) ∘ e)=_
  rw [←PMF.map_comp,uniformAcross e,uniformFirst]
private theorem completedLane {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (history : Plan α) (j : ι) (p : Reads α Bool) :
    (PMF.uniformOfFintype (Wide ι α)).map (fun e=>p.eval (complete history (permLane e) (tmpLane j e))) =
      (PMF.uniformOfFintype (World α)).map (fun w=>p.eval w) := by
  let F:=fun v : World α × World α=>p.eval (complete history v.1 v.2)
  rw [show (fun e : Wide ι α=>p.eval (complete history (permLane e) (tmpLane j e)))=(fun e=>F (permLane e,tmpLane j e)) by rfl,twoLanes,←paired]
  let readResult:=fun v : Transcript α×Transcript α=>p.finish v.2
  have eq:=congrArg (fun μ : PMF (Transcript α×Transcript α)=>μ.map readResult) (deferred_recompression_coin_coupling.2 α history p.plan)
  simp only [PMF.map_bind,PMF.map_comp] at eq
  simpa only [readResult,F,Function.comp_def,finishInspect] using eq

private noncomputable def chance {β : Type} [Fintype β] [Nonempty β] (f : β→Bool) := ((PMF.uniformOfFintype β).map f) true
private theorem union {β : Type} [Fintype β] [Nonempty β] (f g : β→Bool) :
    chance (fun e=>(f e || g e)) ≤ chance f + chance g := by
  classical
  simp only [chance,PMF.map_apply,tsum_fintype,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro k hk
  cases h:f k <;>cases t:g k <;>simp [h,t]
private theorem total {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (jobs : List (Request ι α)) (ε : ℝ≥0∞) (all : ∀j∈jobs,chance (fun w=>j.2.eval w) ≤ ε) (history : Plan α) :
    chance (fun e : Wide ι α=>(executeRequests jobs (seen history (permLane e))).eval e) ≤ jobs.length*ε := by
  induction jobs generalizing history with
  | nil=>simp [executeRequests,Reads.eval,chance,PMF.map_const,PMF.pure_apply]
  | cons h tail ih=>
    rcases h with ⟨tag,p⟩
    have pay : chance (fun w=>p.eval w) ≤ ε:=all (tag,p) (by simp)
    have rest : ∀j∈tail,chance (fun w=>j.2.eval w) ≤ ε:=fun j hj=>all _ (by simp [hj])
    have plus : ε+(tail.length:ℝ≥0∞)*ε=(((tag,p)::tail).length:ℝ≥0∞)*ε := by simp [add_mul,add_comm]
    cases tag with
    | none=>
      let f:=fun e : Wide ι α=>p.eval (permLane e)
      let g:=fun e : Wide ι α=>(executeRequests tail (seen (append history p.plan) (permLane e))).eval e
      have rewriteOne (e : Wide ι α) : (executeRequests ((none,p)::tail) (seen history (permLane e))).eval e=(f e || g e) := by
        simp only [executeRequests,bindEval,visitEval,Option.isNone_none,↓reduceIte,Reads.eval]
        simp only [ite_self,seenAppend,f,g,Function.comp_def];rfl
      simp_rw [rewriteOne]
      have one : chance f ≤ ε := by
        change ((PMF.uniformOfFintype (Wide ι α)).map (fun e=>p.eval (permLane e))) true ≤ ε
        rw [firstLane (ι:=ι) (fun w=>p.eval w)]
        exact pay
      exact (union f g).trans ((add_le_add one (ih rest _)).trans_eq plus)
    | some j=>
      let f:=fun e : Wide ι α=>p.eval (complete history (permLane e) (tmpLane j e))
      let g:=fun e : Wide ι α=>(executeRequests tail (seen history (permLane e))).eval e
      have rewriteOne (e : Wide ι α) : (executeRequests ((some j,p)::tail) (seen history (permLane e))).eval e=(f e || g e) := by
        simp only [executeRequests,bindEval,visitEval,Option.isNone_some,Bool.false_eq_true,↓reduceIte,Reads.eval]
        change (p.eval _ || g e)=(p.eval _ || g e)
        congr 2
        funext k
        simp only [Function.comp_apply,complete,seen,List.mem_toFinset]
        by_cases hit:k∈(inspect (permLane e) history).map Prod.fst <;>simp only [hit,ite_true,ite_false] <;>rfl
      simp_rw [rewriteOne]
      have one : chance f ≤ ε := by
        change ((PMF.uniformOfFintype (Wide ι α)).map (fun e=>p.eval (complete history (permLane e) (tmpLane j e)))) true ≤ ε
        rw [completedLane]
        exact pay
      exact (union f g).trans ((add_le_add one (ih rest _)).trans_eq plus)

private theorem law : LifetimeLaw := by
  intro ι α _ _ _ _ jobs ε bound n w addr inj pos enough
  let p:=executeRequests jobs ∅
  have eq:=physical_recompression_transcript_law _ p.plan (fun _=>none) n w addr inj pos enough p.finish
  have plain (env : World (Option ι×α)) : overlay (fun _=>none) env=env:=rfl
  simp only [plain,finishInspect] at eq
  change DynBrooks.coinMeasure w {ω | p.finish (execute p.plan (fun _=>none) (List.ofFn (PhysicalParseCoins.bits addr ω)))=true} ≤ _
  rw [eq]
  simpa only [seen,inspect,List.map_nil,List.toFinset_nil,p,chance] using total jobs ε bound .stop

private theorem batchRisk (k s b : ℕ) (ops : List Op) (hk : 1 ≤ k) (valid : RestrictedSeq k s ops)
    (xs : ParseForest) (inside : ∀x∈xs,x∈workloadForest s ops) :
    let r:=3*((b+16)*Nat.clog 2 s)
    let U:=possibleSymbols r (workloadForest s ops)
    let task:=query (batch U r xs) (fun result=>decide (0<forestEdges result))
    chance (fun env=>task.eval env) ≤ ENNReal.ofReal (1/(s:ℝ)^b) := by
  intro r U task
  let N:=r*(xs.map List.length).sum
  let p:=batch U r xs
  let bad:=fun result : ParseForest=>decide (0<forestEdges result)
  have size : depth p.plan ≤ N := (chronological_shared_parse_workload.1 U r xs).1
  have cmp:=chronological_shared_parse_workload.2 k s b ops hk valid xs inside N 1 Fin.val Fin.val_injective (by decide) le_rfl
  have law:=physical_recompression_transcript_law _ p.plan (fun _=>none) N 1 Fin.val Fin.val_injective (by decide) size (fun t=>bad (p.finish t))
  have plain (env : World (Fin r × ↥U)) : overlay (fun _=>none) env=env:=rfl
  simp only [plain,finishInspect] at law
  have id (e : World (Fin r × ↥U)) : task.eval e=bad (p.eval e) := by simp [task,query,bad,p,bindEval,Reads.eval]
  simp_rw [id]
  unfold chance
  rw [←law]
  simpa only [bad,decide_eq_true_eq,fromTape,p] using cmp

private theorem scalePay {s m b : ℕ} (size : 2 ≤ s) (hm : m ≤ 4*s+1) :
    (m:ℝ≥0∞)*ENNReal.ofReal (1/(s:ℝ)^(b+4)) ≤ ENNReal.ofReal (1/(s:ℝ)^b) := by
  have sr : (2:ℝ) ≤ s := by exact_mod_cast size
  have sm : (m:ℝ) ≤ 4*(s:ℝ)+1 := by exact_mod_cast hm
  have le4 : (m:ℝ) ≤ (s:ℝ)^4 := by
    have a : 2*(s:ℝ) ≤ (s:ℝ)^2 := by nlinarith
    have c : 4*(s:ℝ)^2 ≤ (s:ℝ)^4 := by nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2*(s:ℝ)) a]
    nlinarith
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have pos : 0<(s:ℝ) := by linarith
  rw [pow_add]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right le4 (by positivity : 0 ≤ (s:ℝ)^b)]

theorem solution : LifetimeLaw ∧ ParseLifetimeBound := by
  refine ⟨law,?_⟩
  intro k s b ops hk valid r f U ι _ _ jobs count inside n w addr inj pos big
  have hs : 2 ≤ s := (show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk).trans valid.2.1
  let tasks:=parseRequests U r jobs
  have size : tasks.length=jobs.length := by simp [tasks,parseRequests]
  have bound (j) (hj : j∈tasks) : chance (fun env=>j.2.eval env) ≤ ENNReal.ofReal (1/(s:ℝ)^(b+4)) := by
    obtain ⟨⟨tag,xs⟩,hm,rfl⟩:=List.mem_map.mp hj
    exact batchRisk k s (b+4) ops hk valid xs (inside (tag,xs) hm)
  exact (law ι _ tasks _ bound n w addr inj pos big).trans (scalePay hs (size ▸ count))
