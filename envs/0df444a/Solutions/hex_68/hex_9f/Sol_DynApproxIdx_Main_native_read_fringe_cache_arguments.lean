-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_fringe_cache_arguments
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:07:19.508905+00:00
-- url     : https://prove2.me/submissions/5f723510-96ac-453b-8ba8-a0366af895f0

import Definitions.hex_77.hex_c3.Def_DynApproxIdx_Main_NativeFringeCacheArguments
open DynApproxIdx.Main RangeTree.RAM SignatureArena NativeFragmentSplit TemporarySideJournal NativeFringeCacheArguments
private def Frozen (s d : NatState) := ∀i,i=23 ∨ 62 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1≠23 ∧ x.1<62) ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by rcases hi with rfl|hi <;> omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (putEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem cell' {R ptr off n r : ℕ} (s : NatState) (pr : s.mem r=ptr) (sm:r<64) (lo:128 ≤ ptr) (cap:ptr+off<R)
    (value:s.mem (ptr+off)=n) (fit:n<R) : V R s (cell r off) n := by
  have eq:(cell r off).eval s.mem=n := by simpa [cell,pointer,Expr.eval,Op.nat,pr] using value
  exact ⟨⟨⟨⟨Or.inl sm,pr.trans_lt (by omega)⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem r+off;omega),eq.trans_lt fit⟩,eq⟩

theorem solution : NativeFringeCacheArguments.Spec := by
  refine ⟨?_,?_⟩
  · intro R h p s hl hc r63 hp hf hq hqf lp lf lq lqf
    let a:Assigns:=[(40,cell 63 13,p.persistentSide),(41,cell 63 14,p.persistentFlag),(42,cell 63 15,p.querySide),(43,cell 63 16,p.queryFlag)]
    let d:=vals a s
    have read (u : NatState) (eq : Frozen s u) (i x : ℕ) (fit:i<17) (val:s.mem (h+i)=x) (bound:x<R) : V R u (cell 63 i) x :=
      cell' u ((eq _ (.inr (by decide))).trans r63) (by decide) hl (by omega) ((eq _ (.inr (by omega))).trans val) bound
    have ok : Allowed R s a := by
      intro x hx;simp only [a,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals refine ⟨by dsimp only;decide,?_⟩;intro u eq
      · exact read u eq 13 _ (by decide) hp lp
      · exact read u eq 14 _ (by decide) hf lf
      · exact read u eq 15 _ (by decide) hq lq
      · exact read u eq 16 _ (by decide) hqf lqf
    obtain ⟨di,doo,frame⟩:=valuesKeep a s
    have un : (a.map Prod.fst).Nodup := by change ([40,41,42,43]:List ℕ).Nodup;decide
    have get (i : ℕ) (e : Expr) (x : ℕ) (h:(i,e,x)∈a) : d.mem i=x := loaded a s un h
    refine ⟨d,evalPlan a ok _ (fun _ _=>rfl),?_,?_,?_,?_,di,doo,?_⟩
    · exact get 40 (cell 63 13) _ (by simp [a])
    · exact get 41 (cell 63 14) _ (by simp [a])
    · exact get 42 (cell 63 15) _ (by simp [a])
    · exact get 43 (cell 63 16) _ (by simp [a])
    · intro i free
      apply frame i
      intro x hx eq
      have h : i∈a.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
      exact free (show i∈(a.map Prod.fst).toFinset from List.mem_toFinset.mpr h)
  · dsimp [NativeFringeCacheArguments.program,assigns,fields,cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
