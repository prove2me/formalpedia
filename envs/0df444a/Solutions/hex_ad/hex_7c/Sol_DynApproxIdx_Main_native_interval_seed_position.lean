-- Prove2me | solution 1 for DynApproxIdx.Main.native_interval_seed_position
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T00:45:02.586341+00:00
-- url     : https://prove2.me/submissions/f4558639-d2d5-43e5-95c4-ed2dfac48ea2

import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe
import Definitions.hex_af.hex_95.Def_DynApproxIdx_Main_NativeIntervalSeedPosition
import Theorems.hex_ec.hex_6a.Thm_DynApproxIdx_Main_native_seed_probe_witness
import Theorems.hex_75.hex_4b.Thm_DynApproxIdx_Main_native_errata_terminal_binary_search
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeTerminalBisect DynApproxIdx.Main.NativeSeedProbe
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private theorem conserve {base lo hi:ℕ} {keys:Array ℕ} {s:NatState} (ok:Ready base lo hi keys s) (lb:128 ≤ base)
    (j v:ℕ) (small:j<64) (rest:j≠48 ∧ j≠49 ∧ j≠50 ∧ j≠51):Ready base lo hi keys (s.put j v):=by
  have f (i:ℕ) (ne:i≠j):(s.put j v).mem i=s.mem i:=by simp [NatState.put,Function.update_of_ne ne]
  exact ⟨(f _ (by omega)).trans ok.pointer,(f _ (by omega)).trans ok.count,(f _ (by omega)).trans ok.lower,
    (f _ (by omega)).trans ok.upper,fun i h=>(f _ (by omega)).trans (ok.data i h)⟩
private abbrev Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):=e.eval s.mem=x ∧ e.small R s.mem
private theorem vreg {R:ℕ} (s:NatState) (r v:ℕ) (small:r<64) (eq:s.mem r=v) (fit:v<R):Value R s (reg r) v:=⟨eq,Or.inl small,eq ▸ fit⟩
private theorem selectKey {R base lo hi:ℕ} {keys:Array ℕ} {s:NatState} (ok:Ready base lo hi keys s) (lb:128 ≤ base)
    (end_:base+keys.size<R) (fits:∀i (h:i<keys.size),keys[i]<R) (r i:ℕ) (sm:r<64) (arg:s.mem r=i) (ix:i<keys.size):
    Value R s (key r) keys[i]:=by
  have a:(reg 48+reg r:Expr).eval s.mem=base+i:=by change s.mem 48+s.mem r=base+i;rw [ok.pointer,arg]
  have read:s.mem ((reg 48+reg r:Expr).eval s.mem)=keys[i]:=by rw [a];exact ok.data i ix
  exact ⟨read,⟨(vreg s 48 _ (by decide) ok.pointer (by omega)).2,(vreg s r _ sm arg (by omega)).2⟩,Or.inr (a ▸ (by omega)),read ▸ fits _ ix⟩
private theorem branch {R:ℕ} {s:NatState} {e f:Expr} {x y:ℕ} {p q:Cmd} {t:NatState} {n}
    (a:Value R s e x) (b:Value R s f y) (lt:x<y) (path:BEval R p s n t):
    BEval R (.ifLt e f p q) s (1+n) t:=.yes ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact lt) path
private theorem other {R:ℕ} {s:NatState} {e f:Expr} {x y:ℕ} {p q:Cmd} {t:NatState} {n}
    (a:Value R s e x) (b:Value R s f y) (ge:y ≤ x) (path:BEval R q s n t):
    BEval R (.ifLt e f p q) s (1+n) t:=.no ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact ge) path
private theorem testMid {R base lo hi:ℕ} {keys:Array ℕ} (lb:128 ≤ base) (end_:base+keys.size<R) (lf:lo<R)
    (fits:∀i (h:i<keys.size),keys[i]<R):
    Comparator R 2 keys.size (Ready base lo hi keys) (fun j=>¬scratch j) (fun j=>decide (lo ≤ keys[j]?.getD 0)) compareMid:=by
  intro s st ix
  have x:=selectKey st lb end_ fits 62 _ (by decide) rfl ix
  have l:=vreg s 50 _ (by decide) st.lower lf
  have set_ (v:ℕ) (fit:v<R):BEval R (.set 22 (.lit v)) s 1 (s.put 22 v):=.set fit
  by_cases less:keys[s.mem 62]<lo
  · exact ⟨2,_,branch x l less (set_ 0 (by omega)),le_rfl,conserve st lb 22 0 (by decide) (by decide),
      by simp [NatState.put,Array.getElem?_eq_getElem ix,less.not_ge],
      fun j low high=>by simp [NatState.put,Function.update_of_ne (by omega : j≠22)],rfl,rfl,
      fun j hj=>by simp [NatState.put,Function.update_of_ne (fun h=>hj (Or.inl h))]⟩
  · have le:lo≤keys[s.mem 62]:=by omega
    exact ⟨2,_,other x l le (set_ 1 (by omega)),le_rfl,conserve st lb 22 1 (by decide) (by decide),
      by simp [NatState.put,Array.getElem?_eq_getElem ix,le],
      fun j low high=>by simp [NatState.put,Function.update_of_ne (by omega : j≠22)],rfl,rfl,
      fun j hj=>by simp [NatState.put,Function.update_of_ne (fun h=>hj (Or.inl h))]⟩
private theorem finishProbe {R base lo hi i:ℕ} {keys:Array ℕ} {s:NatState} (ok:Ready base lo hi keys s) (lb:128 ≤ base)
    (end_:base+keys.size<R) (fits:∀i (h:i<keys.size),keys[i]<R) (lf:lo<R) (hf:hi<R) (arg:s.mem 60=i) (ir:i<R):
    let result:=(keys[i]?).any (fun x=>decide (lo ≤ x ∧ x ≤ hi))
    ∃n,BEval R NativeSeedProbe.last s n (s.put 22 (if result then 1 else 0)) ∧ n≤4:=by
  intro result
  have a:=vreg s 60 i (by decide) arg ir
  have b:=vreg s 49 keys.size (by decide) ok.count (by omega : keys.size<R)
  have set_ (v:ℕ) (fit:v<R):BEval R (.set 22 (.lit v)) s 1 (s.put 22 v):=.set fit
  by_cases ix:i<keys.size
  · have x:=selectKey ok lb end_ fits 60 i (by decide) arg ix
    have low:=vreg s 50 lo (by decide) ok.lower lf
    have high:=vreg s 51 hi (by decide) ok.upper hf
    by_cases below:keys[i]<lo
    · simp [result,Array.getElem?_eq_getElem ix,below.not_ge]
      exact ⟨3,branch a b ix (branch x low below (set_ 0 (by omega))),by decide⟩
    · have ge:lo≤keys[i]:=by omega
      by_cases tooLarge:hi<keys[i]
      · simp [result,Array.getElem?_eq_getElem ix,ge,tooLarge.not_ge]
        exact ⟨4,branch a b ix (other x low ge (branch high x tooLarge (set_ 0 (by omega)))),le_rfl⟩
      · have inside:keys[i]≤hi:=by omega
        simp [result,Array.getElem?_eq_getElem ix,ge,inside]
        exact ⟨4,branch a b ix (other x low ge (other high x inside (set_ 1 (by omega)))),le_rfl⟩
  · simp [result,Array.getElem?_eq_none (Nat.le_of_not_gt ix)]
    exact ⟨2,other a b (by omega) (set_ 0 (by omega)),by decide⟩
private theorem searchLimit (fuel lo n:ℕ) (test:ℕ→Bool):(TerminalPrefixSearch.seek fuel lo n test).1 ≤ lo+n:=by
  induction fuel generalizing lo n with
  | zero=>simp [TerminalPrefixSearch.seek]
  | succ f ih=>cases n with
    | zero=>simp [TerminalPrefixSearch.seek]
    | succ m=>
      simp only [TerminalPrefixSearch.seek]
      split
      · exact (ih _ _).trans (by omega)
      · exact (ih _ _).trans (by omega)
theorem solution : NativeIntervalSeedPosition.Spec := by
  intro σ base lo hi keys s lb end_ lf hf fits ok ans
  let u:=s.put 60 0
  let z:=u.put 61 keys.size
  have f:BEval (cap σ) (.set 60 0) s 1 u:=.set (by change 0<cap σ;omega)
  have uok:=conserve ok lb 60 0 (by decide) (by decide)
  have g:BEval (cap σ) (.set 61 (reg 49)) u 1 z:=by
    change BEval _ _ _ _ (u.put 61 keys.size);rw [←uok.count]
    exact .set (vreg u 49 _ (by decide) rfl (by rw [uok.count];omega)).2
  have zok:=conserve uok lb 61 keys.size (by decide) (by decide)
  let pred:=fun (j:ℕ)=>decide (lo≤keys[j]?.getD 0)
  let loc:=TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size pred
  have hseed := native_seed_probe_witness σ base lo hi keys s lb end_ lf hf fits ok
  rcases hseed with ⟨_,_,_,_,_,_,_,seedWitness⟩
  have room:compareMid.room:=by repeat' first | apply And.intro | trivial | decide
  obtain ⟨n,t,run_,cost,count,rep,dest,zero,inp,out,keep,_⟩:=native_errata_terminal_binary_search σ 2 keys.size 0 keys.size (Ready base lo hi keys)
    (fun j=>¬scratch j) pred compareMid z (fun _ st r l h v=>conserve st lb r v (by omega) (by omega))
    (fun j hj=>by unfold scratch at hj;unfold untouchedRegister;tauto) (testMid lb end_ lf fits) zok room
    (by omega) (by simp [z,u,NatState.put]) (by simp [z,NatState.put]) (by omega)
  have lim:loc.1 ≤ keys.size:=by simpa [loc] using searchLimit (Nat.clog 2 (keys.size+1)) 0 keys.size pred
  obtain ⟨m,final_,mc⟩:=finishProbe rep lb end_ fits lf hf dest (by change loc.1<cap σ;omega)
  have ev:=Executes.seq f (.seq g (.seq run_ (.seq final_ (.skip _))))
  let v:=t.put 22 (if ans.1 then 1 else 0)
  change BEval (cap σ) NativeSeedProbe.program s _ v at ev
  change n ≤ 1+8*ans.2.length at cost
  refine ⟨_,v,ev,by omega,count,by simp [v,NatState.put],?_,seedWitness,inp,out,?_,?_⟩
  · change v.mem 60=loc.1
    simpa [v,NatState.put,pred,loc] using dest
  · intro j hj
    have ne:=hj;unfold scratch at ne
    simpa [v,z,u,NatState.put,Function.update_of_ne (by tauto : j≠22),Function.update_of_ne (by tauto : j≠60),Function.update_of_ne (by tauto : j≠61)] using keep j hj
  · intro w pc st P ω wide entry code start
    have full:NativeSeedProbe.program.room:=by dsimp only [NativeSeedProbe.program,NativeSeedProbe.last,NativeTerminalBisect.seek,NativeTerminalBisect.step,choose,upper,compareMid,key,cmds,Cmd.room,Expr.need];repeat' first | apply And.intro | trivial | decide
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ full σ w wide s v _ ev P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
