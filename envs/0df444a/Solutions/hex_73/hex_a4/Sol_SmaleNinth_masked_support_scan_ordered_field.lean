-- Prove2me | solution 1 for SmaleNinth.masked_support_scan_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:51:40.214964+00:00
-- url     : https://prove2.me/submissions/eb3db8c1-b7b2-4808-a453-5890ca97ec9c

-- The context-preserving scan and trace footprint proofs are adapted from
-- OpenAI's SupportContext.lean, SupportBundle.lean and RAM/Footprint.lean (Apache-2.0).
import Definitions.hex_0f.hex_f6.Def_OAILP_Recovery_SupportBundleContext
import Definitions.hex_01.hex_b4.Def_OAILP_Recovery_SupportContext
import Definitions.hex_56.hex_2e.Def_OAILP_RAM_CallableWindow
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant
import Definitions.hex_6e.hex_3e.Def_OAILP_RAM_CallableOddCalls
import Theorems.hex_22.hex_fb.Thm_OAI_Optimization_LinearProgramming_RAM_instr_footprint
import Theorems.hex_48.hex_24.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportBundle_Context_raw
import Theorems.hex_41.hex_e6.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportBundle_Context_stable
import Theorems.hex_84.hex_a6.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportRAM_clear_frame
import Theorems.hex_f8.hex_8b.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportRAM_clear_spec
import Theorems.hex_34.hex_8c.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportRAM_initFlags_spec
import Theorems.hex_72.hex_6c.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportRAM_reply_frame
import Theorems.hex_1a.hex_ce.Thm_OAI_Optimization_LinearProgramming_Recovery_SupportRAM_reply_spec
import Lean.Elab.Tactic.Omega

-- inlined helpers from OAI/Optimization/LinearProgramming/RAM/Footprint.lean
section
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM

variable {K : Type*}

namespace Footprint

variable [Zero K] {s : State K} {B C : Nat}

theorem mono (h : Footprint B s) (hBC : B ≤ C) : Footprint C s :=
  ⟨fun i => (h.address i).trans hBC, fun i hi => h.data_zero i (hBC.trans_lt hi),
    fun i hi => h.index_zero i (hBC.trans_lt hi)⟩

end Footprint

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Indirect addressing cannot select an arbitrary location from a scalar. During a valid
step the maximum occupied address and the maximum address-register value grow by at most
one beyond the program and input bounds. -/
theorem step_footprint {p : Program} {s t : State K} {B : Nat} (hp : addressBudget p ≤ B)
    (hs : Footprint B s) (ht : step p s = some t) : Footprint (B+1) t := by
  cases he : s.output with
  | some tag => simp [step, he] at ht
  | none =>
    cases hi : p[s.pc]? with
    | none => simp [step, he, hi] at ht
    | some i =>
      have mem : i.addressBudget ∈ p.map Instr.addressBudget := List.mem_map.mpr
        ⟨i, List.mem_of_getElem? hi, rfl⟩
      obtain hsmall := List.le_sum_of_mem mem
      exact instr_footprint hs (le_trans hsmall hp) (by simpa [step, he, hi] using ht)

/-- After `i` instructions both register files fit in the first `B+i+1` cells. -/
theorem trace_footprint {p : Program} {s : State K} {B k : Nat} {t : Fin (k+1) → State K}
    (hp : addressBudget p ≤ B) (hs : Footprint B s) (ht : Trace p s k t) (i : Fin (k+1)) :
    Footprint (B+i.val) (t i) := by
  induction i using Fin.induction with
  | zero => simpa [ht.1] using hs
  | succ j ih =>
    exact step_footprint (hp.trans (Nat.le_add_right _ _)) ih (ht.2 j)

end RAM
end LinearProgramming
end Optimization
end OAI

end

-- inlined helpers from OAI/Optimization/LinearProgramming/RAM/CallableWindow.lean
section
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM
namespace Callable

/-- A caller may reuse every register outside this finite window without clearing it.
Both arrays vanish there and every indirect address inside the callee is bounded. -/
theorem nativeWindow_trace {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {dims : List ℕ} {xs : List K} {k limit : ℕ} {tr : Fin (k+1) → State K}
    (h : Trace p (start dims xs) k tr) (hk : k≤limit) :
    Footprint (nativeWindow p dims xs + limit) ((tr (Fin.last k)).memory.atPC 0) := by
  let w := nativeWindow p dims xs
  have hp : addressBudget p ≤ w := le_max_left ..
  have hx : xs.length ≤ w := (le_max_left ..).trans (le_max_right ..)
  have hd : dims.length ≤ w := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hm : dims.sum ≤ w := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hi : Footprint w (start dims xs) := Footprint.initial dims xs hx hd
    (fun _ ha => (List.le_sum_of_mem ha).trans hm)
  have he := (trace_footprint hp hi h (Fin.last k)).mono (Nat.add_le_add_left hk w)
  exact ⟨he.address, he.data_zero, he.index_zero⟩

end Callable
end RAM
end LinearProgramming
end Optimization
end OAI

end

-- inlined helpers from OAI/Optimization/LinearProgramming/Recovery/SupportRAM.lean
section
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace SupportRAM

open RAM
open _root_.OAI.Optimization.LinearProgramming.Geometry (deleteCoordinates)

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem advance_spec {n base cursor : ℕ} {S : Finset (Fin n)} (m : Memory K)
    (hq : Layout m base cursor S) (P : K → Prop) (hs : Safe P m) :
    ∃ t, Block.Eval (Safe P) advance m 2 t ∧ Layout t base (cursor+1) S := by
  rcases hq with ⟨hn,hb,hj,hp,hm⟩
  let a := m.putIndex 152 (m.index 152 + 1)
  let t := a.putIndex 153 (a.index 153 + 1)
  have sa : Safe P a := hs
  have st : Safe P t := hs
  refine ⟨t,(Block.Eval.op_incr m 152 152 hs sa).seq (Block.Eval.op_incr a 153 153 sa st),?_⟩
  simp [Layout,t,a,hn,hb,hj,hp,hm,Nat.add_assoc]

theorem suffix_succ {n k l : ℕ} (h : k+(l+1)=n) :
    suffix k (l+1) h = (⟨k,by omega⟩ : Fin n) :: suffix (k+1) l (by omega) := by
  simp only [suffix,List.ofFn_succ]
  congr 1
  congr 1
  funext i
  apply Fin.ext
  simp [Nat.add_comm,Nat.add_left_comm]

end SupportRAM
end Recovery
end LinearProgramming
end Optimization
end OAI

end

-- inlined helpers from OAI/Optimization/LinearProgramming/Recovery/SupportContextFrame.lean
section
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace SupportRAM

open RAM

universe u
variable {K : Type u}

theorem Frame.refl (base n : ℕ) (m : Memory K) : Frame base n m m :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem Frame.trans {base n : ℕ} {a b c : Memory K} (f : Frame base n a b) (g : Frame base n b c) :
    Frame base n a c :=
  ⟨fun p h j k => (g.data p h j k).trans (f.data p h j k),
   fun p h i j k => (g.index p h i j k).trans (f.index p h i j k)⟩

theorem Frame.put_index (base n : ℕ) (m : Memory K) (j x : ℕ)
    (allowed : j=152 ∨ j=153 ∨ j=154 ∨ j=155) : Frame base n m (m.putIndex j x) := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro p h152 h153 h154 h155
  exact Memory.putIndex_ne _ (by omega : p≠j) _

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem execution_end {p : Program} {P Q : State K → Prop} {m t z : State K} {k : ℕ}
    (x : Execution p P m k t) (y : Execution p Q m k z) : t=z := by
  induction x generalizing z with
  | done s _ => cases y; rfl
  | next _ first _ ih =>
    cases y with
    | next _ second tail =>
      have eq := Option.some.inj (first.symm.trans second)
      cases eq
      exact ih tail

private theorem eval_end {P Q : Memory K → Prop} {b : Block} {m t z : Memory K} {k : ℕ}
    (x : Block.Eval P b m k t) (y : Block.Eval Q b m k z) : t=z :=
  congrArg State.memory (execution_end (x.compile_correct (CodeAt.whole (b.compile 0)))
    (y.compile_correct (CodeAt.whole (b.compile 0))))

theorem advance_frame (base n : ℕ) (m t : Memory K) {P : Memory K → Prop}
    (run : Block.Eval P advance m 2 t) : Frame base n m t := by
  let a := m.putIndex 152 (m.index 152+1)
  let u := a.putIndex 153 (a.index 153+1)
  have first : Block.Eval (fun _ : Memory K => True) (.op (.incr 152 152)) m 1 a :=
    Block.Eval.op_incr _ _ _ trivial trivial
  have second : Block.Eval (fun _ : Memory K => True) (.op (.incr 153 153)) a 1 u :=
    Block.Eval.op_incr _ _ _ trivial trivial
  rw [eval_end run (first.seq second)]
  exact (Frame.put_index base n m 152 _ (by decide)).trans (Frame.put_index base n a 153 _ (by decide))

end SupportRAM
end Recovery
end LinearProgramming
end Optimization
end OAI

end

-- inlined helpers from OAI/Optimization/LinearProgramming/Recovery/SupportContext.lean
section
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace SupportRAM

open RAM RAM.Callable
open _root_.OAI.Optimization.LinearProgramming.Geometry (deleteCoordinates)

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem initFlags_framed (P : K → Prop) (one : P 1) (m : Memory K) (n base : ℕ)
    (hs : m.AllData P) (hn : m.index 150=n) (hb : m.index 151=base) (lo : 152 ≤ base) :
    ∃ t, Block.Eval (Memory.AllData P) initFlags m (5*n+7) t ∧
      Layout t base 1 (Finset.univ : Finset (Fin n)) ∧ Frame base n m t := by
  obtain ⟨t,run,layout,ds,ix⟩ := initFlags_spec P one m n base hs hn hb lo
  exact ⟨t,run,layout,⟨fun p h _ o => ds p h o,fun p h i _ _ => ix p h i⟩⟩

theorem markedIteration_run_withContext {n base bound : ℕ} (oracle : Finset (Fin n) → Bool)
    (call : Fragment) (P : K → Prop) (h0 : P 0) (ready context : Memory K → Prop)
    (stable : StableContext base n context) (hc : ContextRealizes call P ready context base bound oracle)
    (lo : 152 ≤ base) (j : Fin n) (S : Finset (Fin n)) (e m : Memory K) (rdy : ready e)
    (se : e.AllData P) (sm : m.AllData P) (hm : Layout m base j.val S) (cm : context m) :
    ∃ e' t, ready e' ∧ e'.AllData P ∧ t.AllData P ∧ context t ∧ Frame base n m t ∧
      Layout t base (j.val+1) (if oracle (S.erase j) then S.erase j else S) ∧
      (markedIteration call).Run P (Odd.memory e m) (bound+32) (Odd.memory e' t) := by
  obtain ⟨a,ea,la,stored⟩ := clear_spec j m hm lo P sm h0
  have fa := clear_frame j m a hm ea
  obtain ⟨e',rdy',se',invoke⟩ := hc j (S.erase j) e a rdy se ea.safe_end la (stable cm fa)
  let b := a.putIndex 154 (oracle (S.erase j)).toNat
  have fb : Frame base n a b := Frame.put_index base n a 154 _ (by decide)
  have lb : Layout b base j.val (S.erase j) := by simpa [Layout,b] using la
  have tag : b.index 154=(oracle (S.erase j)).toNat := by simp [b]
  obtain ⟨c,ec,lc⟩ := reply_spec j b lb stored (oracle (S.erase j)) tag P ea.safe_end
  have fc := reply_frame j b c lb (oracle (S.erase j)) tag ec
  obtain ⟨t,et,lt⟩ := advance_spec c lc P ec.safe_end
  have ft := ((fa.trans fb).trans fc).trans (advance_frame base n c t et)
  have run := (Odd.leaf_run P e se ea).seq
    (invoke.seq ((Odd.leaf_run P e' se' ec).seq (Odd.leaf_run P e' se' et)))
  exact ⟨e',t,rdy',se',et.safe_end,stable cm ft,ft,lt,run.mono (by omega)⟩

theorem markedLoop_run_withContext {n base bound : ℕ} (oracle : Finset (Fin n) → Bool)
    (call : Fragment) (P : K → Prop) (h0 : P 0) (ready context : Memory K → Prop)
    (stable : StableContext base n context) (hc : ContextRealizes call P ready context base bound oracle)
    (lo : 152 ≤ base) (k l : ℕ) (endAt : k+l=n) (S : Finset (Fin n)) (e m : Memory K)
    (rdy : ready e) (se : e.AllData P) (sm : m.AllData P) (hm : Layout m base k S) (cm : context m) :
    ∃ e' t, ready e' ∧ e'.AllData P ∧ t.AllData P ∧ context t ∧ Frame base n m t ∧
      Layout t base n (deleteCoordinates oracle (suffix k l endAt) S).1 ∧
      (markedLoop call).Run P (Odd.memory e m) (l*(bound+34)+1) (Odd.memory e' t) := by
  induction l generalizing k S e m with
  | zero =>
    have hk : k=n := by omega
    have test : (Odd.cond (.addrLT 152 150)).test (Odd.memory e m)=false := by
      rw [Odd.cond_test]; simp [Cond.test,hm.1,hm.2.2.1,hk]
    exact ⟨e,m,rdy,se,sm,cm,Frame.refl base n m,
      by simpa [suffix,deleteCoordinates,hk] using hm,
      by simpa only [markedLoop,Nat.zero_mul,Nat.zero_add] using
        Fragment.Run.loopFalse test (Odd.allData e m se sm) (markedIteration call)⟩
  | succ l ih =>
    let j : Fin n := ⟨k,by omega⟩
    have test : (Odd.cond (.addrLT 152 150)).test (Odd.memory e m)=true := by
      rw [Odd.cond_test]; simp [Cond.test,hm.1,hm.2.2.1,show k<n by omega]
    obtain ⟨e',a,hr,sa,sa',ca,fa,la,one⟩ :=
      markedIteration_run_withContext oracle call P h0 ready context stable hc lo j S e m rdy se sm hm cm
    obtain ⟨e'',t,hr',st,st',ct,ft,lt,rest⟩ := ih (k+1) (by omega) _ e' a hr sa sa' la ca
    refine ⟨e'',t,hr',st,st',ct,fa.trans ft,?_,(Fragment.Run.loopTrue test one rest).mono ?_⟩
    · rw [suffix_succ,deleteCoordinates]; exact lt
    · rw [Nat.succ_mul]; omega

/-- The compiled callback can require all read-only tape and matrix data in the caller
state. The real instructions keep that context on every trial, through ordinary return. -/
theorem markedSearch_run_withContext {m base bound : ℕ} (oracle : Finset (Fin (m+1)) → Bool)
    (call : Fragment) (P : K → Prop) (zero : P 0) (one : P 1) (ready context : Memory K → Prop)
    (stable : StableContext base (m+1) context)
    (hc : ContextRealizes call P ready context base bound oracle) (lo : 152 ≤ base) (e v : Memory K)
    (rdy : ready e) (se : e.AllData P) (sv : v.AllData P) (hn : v.index 150=m+1)
    (hb : v.index 151=base) (cv : context v) :
    ∃ e' t, ready e' ∧ e'.AllData P ∧ t.AllData P ∧ context t ∧ Frame base (m+1) v t ∧
      Layout t base (m+1) (deleteCoordinates oracle ((List.finRange (m+1)).erase 0) Finset.univ).1 ∧
      (markedSearch call).Run P (Odd.memory e v) (4*(5*(m+1)+7)+(m*(bound+34)+1)) (Odd.memory e' t) := by
  obtain ⟨a,init,ha,frame⟩ := initFlags_framed P one v (m+1) base sv hn hb lo
  obtain ⟨e',t,rdy',se',st,ct,tail,ht,run⟩ := markedLoop_run_withContext oracle call P zero ready
    context stable hc lo 1 m (Nat.add_comm 1 m) _ e a rdy se init.safe_end ha (stable cv frame)
  have sched : suffix 1 m (Nat.add_comm 1 m) = (List.finRange (m+1)).erase 0 := by
    rw [← List.ofFn_id,List.ofFn_succ]; simp only [id_eq,List.erase_cons_head,suffix]
    congr 1; funext i; apply Fin.ext; simp [Nat.add_comm]
  exact ⟨e',t,rdy',se',st,ct,frame.trans tail,sched ▸ ht,(Odd.leaf_run P e se init).seq run⟩

end SupportRAM
end Recovery
end LinearProgramming
end Optimization
end OAI

end

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {h m : ℕ} (E : Matrix (Fin h) (Fin (m+1)) K) (side : Bool)
    (check : Program) (steps src cap : ℕ) (oracle : Finset (Fin (m+1)) → Bool)
    (native caller : Memory K) (outside : 256 ≤ src) (two : 2 ≤ cap) (size : h*(m+1)+(m+1) ≤ cap)
    (old : Footprint (cap-1) (native.atPC 0)) (current : SupportBundle.Context E side src cap caller)
    (space : ∀ S, nativeWindow check [h,m+1] (MaskedInput.bundle E S) + steps ≤ cap-1)
    (works : ∀ S, ∃ k ≤ steps, ∃ tr : Fin (k+1) → State K,
      Trace check (start [h,m+1] (MaskedInput.bundle E S)) k tr ∧
      (tr (Fin.last k)).output = some (oracle S).toNat) :
    let call := Fragment.stage (.invoke check 2 (Odd.sink (.index 154)))
    let bound := 19*cap+225+(2*steps+2)
    let base := src+h*(m+1)
    ∃ next out, (SupportRAM.markedSearch call).Run (fun _ : K => True)
      (Odd.memory native caller) (4*(5*(m+1)+7)+(m*(bound+34)+1)) (Odd.memory next out) ∧
      Footprint (cap-1) (next.atPC 0) ∧ SupportBundle.Context E side src cap out ∧
      SupportRAM.Frame base (m+1) caller out ∧
      SupportRAM.Layout out base (m+1) (deleteCoordinates oracle ((List.finRange (m+1)).erase 0) Finset.univ).1 := by
  let call := Fragment.stage (.invoke check 2 (Odd.sink (.index 154)))
  let bound := 19*cap+225+(2*steps+2)
  let base := src+h*(m+1)
  let P := fun _ : K => True
  let ready (state : Memory K) := Footprint (cap-1) (state.atPC 0)
  have callback : SupportRAM.ContextRealizes call P ready (SupportBundle.Context E side src cap)
      base bound oracle := by
    intro j S even odd init se so layout context
    obtain ⟨k, hk, tr, trace, halt⟩ := works S
    have tag : (oracle S).toNat < 2 := by cases oracle S <;> decide
    have allowed (i : Fin (k+1)) (a : ℕ) : P ((tr i).data a) := True.intro
    have run := Odd.invoke_packed 2 (.index 154) P odd [h,m+1] (MaskedInput.bundle E S) tr
      tag so trace allowed halt (fun _ => True.intro)
    have words : (MaskedInput.bundle E S).length ≤ cap := by
      simpa [MaskedInput.bundle, encodedGramInput] using size
    have staged := Fragment.stage_of_run (even.atPC 0) odd src 512 (cap-1) cap
      (MaskedInput.bundle E S) [h,m+1] (context.raw layout) so se True.intro init (by omega)
      words (by simpa using two) run
    have endSpace : ready (tr (Fin.last k)).memory := (nativeWindow_trace trace hk).mono (space S)
    exact ⟨_, endSpace, fun _ => True.intro, staged.mono (by dsimp [bound]; omega)⟩
  obtain ⟨next, out, foot, _, _, context, frame, mask, run⟩ := SupportRAM.markedSearch_run_withContext
    oracle call P True.intro True.intro ready (SupportBundle.Context E side src cap)
    (SupportBundle.Context.stable E side src cap outside) callback (by
      change 152 ≤ src+h*(m+1)
      omega)
    native caller old (fun _ => True.intro) (fun _ => True.intro) current.marked current.flags current
  exact ⟨next, out, run, foot, context, frame, mask⟩
