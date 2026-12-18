-- Prove2me | solution 1 for DynApproxIdx.Main.native_range_tree_build_fragment
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:50:07.003686+00:00
-- url     : https://prove2.me/submissions/13fa332f-206f-42ba-af92-16f1e8b1f9e8

import Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
set_option autoImplicit false
namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open DynBrooks
def CommandLinkSpec : Prop :=
  ∀ (cmd : Cmd) (_room : cmd.room) (σ w : ℕ)
    (_wide : (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (s t : NatState) (n : ℕ) (_trace : BEval (cap σ) cmd s n t) (P : Program)
    (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w) (_entry : c.pc=pc)
    (_code : At P pc (cmd.emit.code pc)) (_start : Matches s (view c)),
    ∃ k, k ≤ (cmd.emit.size+2)*n ∧ (run P ω c k).pc=pc+cmd.emit.size ∧
      Matches t (view (run P ω c k)) ∧
      (∀ j, j< k → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc < pc+cmd.emit.size ∧
        ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ k, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j

theorem catalog_nodup (pts : Points) (l b : ℕ) : (catalog pts l b).Nodup := by
  unfold catalog xOrder
  rw [List.nodup_mergeSort]
  apply List.Nodup.sublist (List.take_sublist _ _)
  apply List.Nodup.sublist (List.drop_sublist _ _)
  rw [List.nodup_mergeSort]
  exact List.nodup_range

theorem len_catalog (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog,xOrder]

theorem agree_represents {w : ℕ} {pts : Points} {S : Set ℕ} {c : Config w} {t : NatState}
    (mt : Matches t (view c)) (lay : Layout t.mem pts S) : Represents c pts S := by
  have eq (a : ℕ) (ha : 128≤ a) : (c.mem a).toNat=t.mem a := mt.mem a (.inr ha)
  refine ⟨(mt.mem 4 (.inl (by decide))).trans lay.1,?_,?_,?_⟩
  · intro i hi
    rw [eq _ (by unfold addr;omega),eq _ (by unfold addr;omega)]
    exact lay.2.1 i hi
  · intro r i hr
    rw [eq _ (by unfold addr;omega)];exact lay.2.2.1 r i hr
  · intro l hl b hb
    have cat := lay.2.2.2 l hl b hb
    constructor
    · intro r i hr
      rw [eq _ (by unfold addr;omega),eq _ (by unfold addr;omega),eq _ (by unfold addr;omega)]
      exact cat.1 r i hr
    · intro k hk r hr
      rw [eq _ (by unfold addr;omega)]
      exact cat.2 k hk r hr

end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open DynBrooks
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
variable {pts : Points} {σ R i j k : ℕ} {s t : NatState}

theorem big (σ : ℕ) : 128+8*σ< cap σ := by
  have h := Nat.pow_le_pow_right (by omega : 0< σ+3) (by decide : 5≤8)
  unfold cap
  nlinarith [Nat.zero_le (σ^5),Nat.zero_le (σ^4),Nat.zero_le (σ^3),Nat.zero_le (σ^2)]

theorem sized (hw : BoundedWords (pointWords pts) σ) : pts.length ≤ σ := hw _ (by simp [pointWords])

def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
variable {e f a b l : Expr} {x y z u v : ℕ}
theorem readreg (hr : i<64) (eq : s.mem i=x) (bound : x< R) : Val R s (reg i) x :=
  ⟨⟨.inl hr,eq.trans_lt bound⟩,eq⟩
theorem lit (lt : i< R) : Val R s (.lit i) i := ⟨lt,rfl⟩
theorem Val.add (h : Val R s a x) (g : Val R s b y) : Val R s (a+b) (x+y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Nat.add h.2 g.2⟩
theorem Val.sub (h : Val R s a x) (g : Val R s b y) : Val R s (a-b) (x-y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Nat.sub h.2 g.2⟩
theorem Val.mul (h : Val R s a x) (g : Val R s b y) : Val R s (a*b) (x*y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Nat.mul h.2 g.2⟩
theorem Val.div (h : Val R s a x) (g : Val R s b y) : Val R s (a/b) (x/y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Nat.div h.2 g.2⟩
theorem Val.min (h : Val R s a x) (g : Val R s b y) : Val R s (.bin .min a b) (min x y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Min.min h.2 g.2⟩
theorem Val.pair (h : Val R s a x) (g : Val R s b y) : Val R s (.bin .pair a b) (Nat.pair x y) :=
  ⟨⟨h.1,g.1⟩,congrArg₂ Nat.pair h.2 g.2⟩
theorem Val.index (bg : 128< R) (hf : Val R s f x) (hl : Val R s l y) (hb : Val R s b z) (ha : Val R s a u) :
    Val R s (address f l b a) (addr x y z u) :=
  (lit bg).add (hf.pair (hl.pair (hb.pair ha)))
theorem load (bg : 128< R) (hf : Val R s f x) (hl : Val R s l y) (hb : Val R s b z) (ha : Val R s a u)
    (get : s.mem (addr x y z u)=v) (lt : v< R) : Val R s (table f l b a) v := by
  have ix := Val.index bg hf hl hb ha
  have eq : s.mem ((address f l b a).eval s.mem)=v := by rw [ix.2,get]
  exact ⟨⟨ix.1,.inr (ix.2.symm ▸ (Nat.le_add_right _ _ : 128≤ addr x y z u)),eq.trans_lt lt⟩,eq⟩
theorem setreg (i : ℕ) (h : Val R s e x) : BEval R (.set i e) s 1 (s.put i x) := by
  rw [←h.2];exact .set h.1
theorem store (bg : 128< R) (hf : Val R s f x) (hl : Val R s l y) (hb : Val R s b z) (ha : Val R s a u)
    (val : Val R s e v) : BEval R (setTable f l b a e) s 1 (s.put (addr x y z u) v) := by
  have ix := Val.index bg hf hl hb ha
  rw [←val.2,←ix.2]
  exact .store ix.1 (.inr (by rw [ix.2];exact Nat.le_add_right _ _)) val.1

theorem put_reg (s : NatState) (a b c d v i : ℕ) (h : i<128) :
    (s.put (addr a b c d) v).mem i=s.mem i :=
  Function.update_of_ne (by unfold addr;omega) _ _
theorem put_heap (s : NatState) (a b c d v i : ℕ) (h : i<128) :
    (s.put i v).mem (addr a b c d)=s.mem (addr a b c d) :=
  Function.update_of_ne (by unfold addr;omega) _ _
theorem put_cell (s : NatState) (a b c d v f l j k : ℕ) :
    (s.put (addr a b c d) v).mem (addr f l j k)=
    if f=a ∧ l=b ∧ j=c ∧ k=d then v else s.mem (addr f l j k) := by
  simp [NatState.put,Function.update_apply,addr,Nat.pair_eq_pair]

def Triples (ps : Points) := ps.flatMap (fun p => [p.1,p.2.1,p.2.2])
def Coords (ps : Points) (m : ℕ→ℕ) :=
  m 4=ps.length ∧ ∀ j< ps.length, m (addr 0 0 0 j)=(point ps j).1 ∧ m (addr 1 0 0 j)=(point ps j).2.1
def Raw (ps : Points) (m : ℕ→ℕ) :=
  Coords ps m ∧ ∀ j< ps.length, m (addr 7 0 0 j)=j
def Reading (ps : Points) (tail : List ℕ) (i : ℕ) (s : NatState) :=
  s.input=Triples (ps.drop i)++tail ∧ s.mem 4=ps.length ∧ s.mem 5=i ∧
  ∀ j< i, s.mem (addr 0 0 0 j)=(point ps j).1 ∧ s.mem (addr 1 0 0 j)=(point ps j).2.1 ∧ s.mem (addr 7 0 0 j)=j

variable {tail : List ℕ}
theorem input_one (hw : BoundedWords (pointWords pts) σ) (h : Reading pts tail i s) (lt : i< pts.length) :
    ∃ t, BEval (cap σ) (.seq inputPoint (incr 5)) s 7 t ∧ t.output=s.output ∧ Reading pts tail (i+1) t := by
  obtain ⟨hin,h4,h5,done⟩ := h
  have bg := big σ;have sz := sized hw
  let p := pts[i]
  let rest := Triples (pts.drop (i+1))++tail
  have eq : point pts i=p := by simp [point,p,lt]
  have hp : p∈pts := List.getElem_mem lt
  have ok (z : ℕ) (hz : z∈[p.1,p.2.1,p.2.2]) : z< cap σ := by
    have hz' := hw z (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hz⟩))
    omega
  have hx := ok p.1 (by simp)
  have hy := ok p.2.1 (by simp)
  have hv := ok p.2.2 (by simp)
  have inp : s.input=p.1::p.2.1::p.2.2::rest := by rw [hin,List.drop_eq_getElem_cons lt];rfl
  let a := {s.put 6 p.1 with input:=p.2.1::p.2.2::rest}
  let b := a.put (addr 0 0 0 i) p.1
  let c := {b.put 6 p.2.1 with input:=p.2.2::rest}
  let d := c.put (addr 1 0 0 i) p.2.1
  let e := {d.put 6 p.2.2 with input:=rest}
  let f := e.put (addr 7 0 0 i) i
  have ea : BEval (cap σ) (.read 6) s 1 a := .read inp hx
  have a5 : a.mem 5=i := by simp [a,NatState.put,h5]
  have eb : BEval (cap σ) (setTable 0 0 0 (reg 5) (reg 6)) a 1 b :=
    store (by omega) (lit (i:=0) (by omega)) (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      (readreg (by decide) a5 (by omega)) (readreg (by decide) (by simp [a,NatState.put]) hx)
  have ec : BEval (cap σ) (.read 6) b 1 c := .read rfl hy
  have c5 : c.mem 5=i := by
    have b5 : b.mem 5=i := (put_reg _ _ _ _ _ _ _ (by decide)).trans a5
    simp [c,NatState.put,b5]
  have ed : BEval (cap σ) (setTable 1 0 0 (reg 5) (reg 6)) c 1 d :=
    store (by omega) (lit (i:=1) (by omega)) (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      (readreg (by decide) c5 (by omega)) (readreg (by decide) (by simp [c,NatState.put]) hy)
  have ee : BEval (cap σ) (.read 6) d 1 e := .read rfl hv
  have e5 : e.mem 5=i := by
    have d5 : d.mem 5=i := (put_reg _ _ _ _ _ _ _ (by decide)).trans c5
    simp [e,NatState.put,d5]
  have ef : BEval (cap σ) (setTable 7 0 0 (reg 5) (reg 5)) e 1 f :=
    store (by omega) (lit (i:=7) (by omega)) (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      (readreg (by decide) e5 (by omega)) (readreg (by decide) e5 (by omega))
  have f5 : f.mem 5=i := (put_reg _ _ _ _ _ _ _ (by decide)).trans e5
  have eg : BEval (cap σ) (incr 5) f 1 (f.put 5 (i+1)) :=
    setreg 5 ((readreg (by decide) f5 (by omega)).add (lit (i:=1) (by omega)))
  refine ⟨_,.seq (.seq ea (.seq eb (.seq ec (.seq ed (.seq ee (.seq ef (.skip _))))))) eg,rfl,rfl,?_,?_,?_⟩
  · simp (disch:=omega) [f,e,d,c,b,a,NatState.put,Function.update_apply,addr,h4]
  · simp [NatState.put]
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|jl
    · simp (disch:=omega) [f,e,d,c,b,a,NatState.put,Function.update_apply,addr,Nat.pair_eq_pair,eq]
    · obtain ⟨h0,h1,h7⟩ := done j jl
      simp (disch:=omega) [f,e,d,c,b,a,NatState.put,Function.update_apply,Nat.pair_eq_pair,show j≠i by omega,addr] at h0 h1 h7 ⊢
      exact ⟨h0,h1,h7⟩

theorem read_loop (hw : BoundedWords (pointWords pts) σ) (h : Reading pts tail i s) (n : ℕ)
    (endAt : i+n=pts.length) :
    ∃ t, BEval (cap σ) (.whileLt (reg 5) (reg 4) (.seq inputPoint (incr 5))) s (8*n+1) t ∧
    t.input=tail ∧ t.output=s.output ∧ Raw pts t.mem := by
  have bg := big σ;have sz := sized hw
  induction n generalizing i s with
  | zero =>
    obtain ⟨hin,h4,h5,done⟩ := h
    simp only [Nat.add_zero] at endAt
    subst i
    refine ⟨_,.stop ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 4≤ s.mem 5;omega),by simpa [Triples] using hin,rfl,
      ⟨h4,fun j hj => ⟨(done j hj).1,(done j hj).2.1⟩⟩,fun j hj => (done j hj).2.2⟩
  | succ n ih =>
    obtain ⟨u,eu,ou,hu⟩ := input_one hw h (by omega)
    obtain ⟨t,et,it,ot,raw⟩ := ih hu (by omega)
    have h4 := h.2.1;have h5 := h.2.2.1
    rw [show 8*(n+1)+1=1+7+(8*n+1) by omega]
    exact ⟨_,.more ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 5< s.mem 4;omega) eu et,it,ot.trans ou,raw⟩

theorem read_arrays (hw : BoundedWords (pointWords pts) σ) (hin : s.input=pointWords pts++tail) :
    ∃ t, BEval (cap σ) inputArrays s (1+(1+(8*pts.length+1))) t ∧
    t.input=tail ∧ t.output=s.output ∧ Raw pts t.mem := by
  have bg := big σ;have sz := sized hw
  let a := {s.put 4 pts.length with input:=Triples pts++tail}
  have ea : BEval (cap σ) (.read 4) s 1 a := .read hin (by omega)
  have eb : BEval (cap σ) (.set 5 0) a 1 (a.put 5 0) := .set (by change 0< cap σ;omega)
  have h : Reading pts tail 0 (a.put 5 0) := by simp [Reading,a,NatState.put]
  obtain ⟨t,et,it,ot,raw⟩ := read_loop hw h pts.length (Nat.zero_add _)
  exact ⟨_,.seq ea (.seq eb et),it,ot,raw⟩
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
def leKey (key : ℕ→ℕ) (i j : ℕ) := decide (key i ≤ key j)
variable (key : ℕ→ℕ)

theorem merge_assoc (xs ys zs : List ℕ) :
    (xs.merge ys (leKey key)).merge zs (leKey key) =
    xs.merge (ys.merge zs (leKey key)) (leKey key) := by
  match xs,ys,zs with
  | [],ys,zs => simp
  | xs,[],zs => simp
  | xs,ys,[] => simp
  | x::xs,y::ys,z::zs =>
    by_cases xy : key x ≤ key y
    · have hxy : leKey key x y := by simp [leKey,xy]
      by_cases yz : key y ≤ key z
      · have hyz : leKey key y z := by simp [leKey,yz]
        have hxz : leKey key x z := by simp [leKey,xy.trans yz]
        simp only [List.cons_merge_cons,hxy,hyz,hxz,if_true]
        rw [merge_assoc xs (y::ys) (z::zs),List.cons_merge_cons_pos _ _ _ hyz]
      · have hyz : ¬leKey key y z := by simp [leKey,yz]
        by_cases xz : key x ≤ key z
        · have hxz : leKey key x z := by simp [leKey,xz]
          simp only [List.cons_merge_cons,hxy,hyz,hxz,if_true,if_false,Bool.false_eq_true]
          rw [merge_assoc xs (y::ys) (z::zs),List.cons_merge_cons_neg _ _ _ hyz]
        · have hxz : ¬leKey key x z := by simp [leKey,xz]
          simp only [List.cons_merge_cons,hxy,hyz,hxz,if_true,if_false,Bool.false_eq_true]
          rw [← List.cons_merge_cons_pos _ _ _ hxy,merge_assoc (x::xs) (y::ys) zs]
    · have hxy : ¬leKey key x y := by simp [leKey,xy]
      by_cases yz : key y ≤ key z
      · have hyz : leKey key y z := by simp [leKey,yz]
        simp only [List.cons_merge_cons,hxy,hyz,if_true,if_false,Bool.false_eq_true]
        rw [merge_assoc (x::xs) ys (z::zs)]
      · have hyz : ¬leKey key y z := by simp [leKey,yz]
        have hxz : ¬leKey key x z := by simp [leKey,show ¬key x ≤ key z by omega]
        simp only [List.cons_merge_cons,hxy,hyz,hxz,if_true,if_false,Bool.false_eq_true]
        rw [← List.cons_merge_cons_neg _ _ _ hxy,merge_assoc (x::xs) (y::ys) zs]
termination_by xs.length+ys.length+zs.length
decreasing_by all_goals simp;all_goals omega

def runs (xs : List ℕ) := xs.foldr (fun i ys=>[i].merge ys (leKey key)) []
theorem runs_append (xs ys : List ℕ) :
    runs key (xs++ys)=(runs key xs).merge (runs key ys) (leKey key) := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    change [x].merge (runs key (xs++ys)) (leKey key) =
      ([x].merge (runs key xs) (leKey key)).merge (runs key ys) (leKey key)
    rw [ih,merge_assoc]

theorem sort_runs (xs : List ℕ) : xs.mergeSort (leKey key)=runs key xs := by
  match xs with
  | [] => simp [runs]
  | [a] => simp [runs]
  | a::b::xs =>
    rw [List.mergeSort]
    simp only [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
    rw [sort_runs (_ :: _ :: xs |>.take _), sort_runs (_ :: _ :: xs |>.drop _),←runs_append,List.take_append_drop]
termination_by xs.length
decreasing_by all_goals simp;all_goals omega

theorem sort_append (xs ys : List ℕ) :
    (xs++ys).mergeSort (leKey key) =
    (xs.mergeSort (leKey key)).merge (ys.mergeSort (leKey key)) (leKey key) := by
  rw [sort_runs,runs_append,sort_runs,sort_runs]
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000
structure Job where
  left : Expr → Expr
  right : Expr → Expr
  key : Expr → Expr
  emit : Expr → Expr → Cmd
  xs : List ℕ
  ys : List ℕ
  cmp : ℕ → ℕ
  dst : ℕ → ℕ
variable (J : Job)
def Job.N := J.xs.length + J.ys.length
def Job.merged := J.xs.merge J.ys (leKey J.cmp)
def Job.cmd := mergeRuns (reg 10) (reg 11) J.left J.right J.key J.emit
def Job.step :=
  let l := cmds [.set 33 (J.left (reg 30)), incr 30]
  let r := cmds [.set 33 (J.right (reg 31)), incr 31]
  Cmd.ifLt (reg 30) (reg 10)
    (.ifLt (reg 31) (reg 11)
      (.ifLt (J.key (J.right (reg 31))) (J.key (J.left (reg 30))) r l) l) r
def Job.loop := Cmd.whileLt (reg 32) (reg 10+reg 11)
  (.seq (cmds [J.step,J.emit (reg 32) (reg 33)]) (incr 32))
def Job.Frame (s t : NatState) := t.input=s.input ∧ t.output=s.output ∧
  ∀ a, (a<30 ∨ 33< a) → (∀ i< J.N, a≠J.dst i) → t.mem a=s.mem a
structure Job.OK (R : ℕ) (s : NatState) : Prop where
  big : 128< R
  fit : J.N< R
  inj : Function.Injective J.dst
  high : ∀ i, 128≤ J.dst i
  h10 : s.mem 10=J.xs.length
  h11 : s.mem 11=J.ys.length
  left : ∀ u, J.Frame s u → ∀ i x, u.mem 30=i → J.xs[i]?=some x →
    Val R u (J.left (reg 30)) x ∧ Val R u (J.key (J.left (reg 30))) (J.cmp x) ∧ x< R
  right : ∀ u, J.Frame s u → ∀ i x, u.mem 31=i → J.ys[i]?=some x →
    Val R u (J.right (reg 31)) x ∧ Val R u (J.key (J.right (reg 31))) (J.cmp x) ∧ x< R
  emit : ∀ u, J.Frame s u → ∀ i x, u.mem 32=i → u.mem 33=x → i< J.N → x< R →
    BEval R (J.emit (reg 32) (reg 33)) u 1 (u.put (J.dst i) x)

variable {J} {s t z : NatState} {R i j k : ℕ}
theorem Job.Frame.refl (s : NatState) : J.Frame s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩
theorem Job.Frame.trans (f : J.Frame s t) (g : J.Frame t z) : J.Frame s z :=
  ⟨g.1.trans f.1,g.2.1.trans f.2.1,fun a h n=>(g.2.2 a h n).trans (f.2.2 a h n)⟩
theorem Job.Frame.put (f : J.Frame s t) (r v : ℕ) (lo : 30≤ r) (hi : r≤33) : J.Frame s (t.put r v) :=
  f.trans ⟨rfl,rfl,fun a h _ => Function.update_of_ne (by omega) _ _⟩
theorem Job.Frame.reg (f : J.Frame s t) (h : J.OK R s) (a : ℕ) (lt : a<30) : t.mem a=s.mem a :=
  f.2.2 a (.inl lt) (fun i _=>by have := h.high i;omega)
def remain (J : Job) (i j : ℕ) := (J.xs.drop i).merge (J.ys.drop j) (leKey J.cmp)
def Taken (J : Job) (R : ℕ) (s t : NatState) (i j : ℕ) (x : ℕ) :=
  t.mem 30=i ∧ t.mem 31=j ∧ t.mem 33=x ∧ x< R ∧
  t.input=s.input ∧ t.output=s.output ∧ ∀ a, a<30 ∨ 33< a ∨ a=32 → t.mem a=s.mem a

theorem takeL (bg : 128< R) (vi : s.mem 30=i) (vj : s.mem 31=j) (small : i< R)
    {x : ℕ} (val : Val R s (J.left (reg 30)) x) (hx : x< R) :
    ∃ u, BEval R (cmds [.set 33 (J.left (reg 30)), incr 30]) s 2 u ∧ Taken J R s u (i+1) j x := by
  have eq : (s.put 33 x).mem 30=i := by simp [NatState.put,vi]
  refine ⟨_,.seq (setreg 33 val) (.seq (setreg 30 ((readreg (by decide) eq small).add
    (lit (i:=1) (by omega)))) (.skip _)),?_,?_,?_,hx,rfl,rfl,?_⟩
  all_goals first | simp [NatState.put,vj] | skip
  all_goals intro a ha;simp [NatState.put,Function.update_apply] <;> split_ifs <;> first | rfl | omega

theorem takeR (bg : 128< R) (vi : s.mem 30=i) (vj : s.mem 31=j) (small : j< R)
    {x : ℕ} (val : Val R s (J.right (reg 31)) x) (hx : x< R) :
    ∃ u, BEval R (cmds [.set 33 (J.right (reg 31)), incr 31]) s 2 u ∧ Taken J R s u i (j+1) x := by
  have eq : (s.put 33 x).mem 31=j := by simp [NatState.put,vj]
  refine ⟨_,.seq (setreg 33 val) (.seq (setreg 31 ((readreg (by decide) eq small).add
    (lit (i:=1) (by omega)))) (.skip _)),?_,?_,?_,hx,rfl,rfl,?_⟩
  all_goals first | simp [NatState.put,vi] | skip
  all_goals intro a ha;simp [NatState.put,Function.update_apply] <;> split_ifs <;> first | rfl | omega

theorem pick (h : J.OK R s) (f : J.Frame s t) (vi : t.mem 30=i) (vj : t.mem 31=j)
    (il : i≤ J.xs.length) (jl : j≤ J.ys.length) (pos : i+j< J.N) :
    ∃ m u p q x, BEval R J.step t m u ∧ m≤5 ∧ Taken J R t u p q x ∧ p≤ J.xs.length ∧
      q≤ J.ys.length ∧ p+q=i+j+1 ∧ remain J i j=x::remain J p q := by
  have bg := h.big;have fit := h.fit;unfold Job.N at fit pos
  have a := (f.reg h 10 (by decide)).trans h.h10
  have b := (f.reg h 11 (by decide)).trans h.h11
  have testL : (reg 30).small R t.mem ∧ (reg 10).small R t.mem :=
    ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have testR : (reg 31).small R t.mem ∧ (reg 11).small R t.mem :=
    ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  by_cases left : i< J.xs.length
  · obtain ⟨vx,kx,hx⟩ := h.left t f i _ vi (List.getElem?_eq_getElem left)
    obtain ⟨u,eu,hu⟩ := takeL bg vi vj (by omega) vx hx
    have ltest : (reg 30).eval t.mem < (reg 10).eval t.mem := by change t.mem 30< t.mem 10;omega
    by_cases right : j< J.ys.length
    · obtain ⟨vy,ky,hy⟩ := h.right t f j _ vj (List.getElem?_eq_getElem right)
      have rtest : (reg 31).eval t.mem < (reg 11).eval t.mem := by change t.mem 31< t.mem 11;omega
      by_cases less : J.cmp J.ys[j]< J.cmp J.xs[i]
      · obtain ⟨v,ev,hv⟩ := takeR bg vi vj (by omega) vy hy
        refine ⟨_,_,_,_,_,.yes testL ltest (.yes testR rtest (.yes ⟨ky.1,kx.1⟩
          (by rw [kx.2,ky.2];exact less) ev)),by decide,hv,il,right,by omega,?_⟩
        unfold remain
        rw [List.drop_eq_getElem_cons left,List.drop_eq_getElem_cons right,List.cons_merge_cons_neg]
        simp [leKey,less,not_le_of_gt less]
      · refine ⟨_,_,_,_,_,.yes testL ltest (.yes testR rtest (.no ⟨ky.1,kx.1⟩
          (by rw [kx.2,ky.2];omega) eu)),by decide,hu,left,jl,by omega,?_⟩
        unfold remain
        rw [List.drop_eq_getElem_cons left,List.drop_eq_getElem_cons right,List.cons_merge_cons_pos]
        simp [leKey,le_of_not_gt less]
    · refine ⟨_,_,_,_,_,.yes testL ltest (.no testR (by change t.mem 11≤ t.mem 31;omega) eu),
        by decide,hu,left,jl,by omega,?_⟩
      unfold remain
      rw [List.drop_eq_getElem_cons left,List.drop_eq_nil_of_le (by omega : J.ys.length≤ j)]
      simp
  · have right : j< J.ys.length := by omega
    obtain ⟨vy,_,hy⟩ := h.right t f j _ vj (List.getElem?_eq_getElem right)
    obtain ⟨v,ev,hv⟩ := takeR bg vi vj (by omega) vy hy
    refine ⟨_,_,_,_,_,.no testL (by change t.mem 10≤ t.mem 30;omega) ev,by decide,hv,il,right,by omega,?_⟩
    unfold remain
    rw [List.drop_eq_getElem_cons right,List.drop_eq_nil_of_le (by omega : J.xs.length≤ i)]
    simp

theorem merge_loop (h : J.OK R s) (n : ℕ) (f : J.Frame s t)
    (vi : t.mem 30=i) (vj : t.mem 31=j) (vk : t.mem 32=i+j)
    (il : i≤ J.xs.length) (jl : j≤ J.ys.length) (fuel : i+j+n=J.N) :
    ∃ m w, BEval R J.loop t m w ∧ m≤8*n+1 ∧ J.Frame s w ∧
    (∀ a< i+j,w.mem (J.dst a)=t.mem (J.dst a)) ∧
    ∀ r x, (remain J i j)[r]?=some x → w.mem (J.dst (i+j+r))=x := by
  have fit := h.fit;have bg := h.big
  induction n generalizing t i j with
  | zero =>
    have a := (f.reg h 10 (by decide)).trans h.h10
    have b := (f.reg h 11 (by decide)).trans h.h11
    unfold Job.N at fit fuel
    refine ⟨_,_,.stop ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change t.mem 10+t.mem 11≤ t.mem 32;omega),by decide,f,fun _ _=>rfl,?_⟩
    simp [remain,show i=J.xs.length by omega,show j=J.ys.length by omega]
  | succ n ih =>
    have pos : i+j< J.N := by omega
    obtain ⟨m,u,p,q,x,eu,mb,hu,pl,ql,eq,cons⟩ := pick h f vi vj il jl pos
    obtain ⟨u30,u31,u33,xr,ui,uo,um⟩ := hu
    have fu : J.Frame s u := f.trans ⟨ui,uo,fun a ha _=>um a (by omega)⟩
    have u32 := (um 32 (by decide)).trans vk
    let v := u.put (J.dst (i+j)) x
    have ev : BEval R (J.emit (reg 32) (reg 33)) u 1 v := h.emit u fu _ _ u32 u33 pos xr
    have fv : J.Frame s v :=
      fu.trans ⟨rfl,rfl,fun a _ ne => Function.update_of_ne (ne _ pos) _ _⟩
    have high := h.high (i+j)
    have vr (r : ℕ) (hr : r<128) : v.mem r=u.mem r := Function.update_of_ne (by omega) _ _
    have v32 := (vr 32 (by decide)).trans u32
    let z := v.put 32 (i+j+1)
    have ez : BEval R (incr 32) v 1 z :=
      setreg 32 ((readreg (by decide) v32 (by omega)).add (lit (i:=1) (by omega)))
    have z30 : z.mem 30=p := by simp [z,NatState.put,vr 30 (by decide),u30]
    have z31 : z.mem 31=q := by simp [z,NatState.put,vr 31 (by decide),u31]
    have z32 : z.mem 32=p+q := by simp [z,NatState.put,eq]
    obtain ⟨k,w,ew,kb,fw,prior,result⟩ := ih (fv.put 32 _ (by decide) (by decide)) z30 z31 z32 pl ql (by omega)
    have a := (f.reg h 10 (by decide)).trans h.h10
    have b := (f.reg h 11 (by decide)).trans h.h11
    have test : (reg 32).small R t.mem ∧ (reg 10+reg 11 : Expr).small R t.mem := by
      unfold Job.N at fit fuel
      exact ⟨⟨.inl (by decide),by omega⟩,⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
    have lt : (reg 32).eval t.mem < (reg 10+reg 11 : Expr).eval t.mem := by
      change t.mem 32< t.mem 10+t.mem 11
      unfold Job.N at pos;omega
    refine ⟨_,_,.more test lt (.seq (.seq eu (.seq ev (.skip _))) ez) ew,by omega,fw,?_,?_⟩
    · intro r hr
      have hR := h.high r
      have ne : J.dst r≠J.dst (i+j) := fun e => (Nat.ne_of_lt hr) (h.inj e)
      rw [prior r (by omega)]
      exact (Function.update_of_ne (by omega : J.dst r≠32) _ _).trans
        ((Function.update_of_ne ne _ _).trans (um _ (by omega)))
    · intro r y hy
      rw [cons] at hy
      cases r with
      | zero =>
        simp at hy
        subst y
        rw [Nat.add_zero,prior _ (by omega)]
        simp [z,v,NatState.put,Function.update_of_ne (by omega : J.dst (i+j)≠32)]
      | succ r =>
        rw [show i+j+(r+1)=p+q+r by omega]
        exact result r y (by simpa using hy)

theorem run_merge (h : J.OK R s) :
    ∃ n t, BEval R J.cmd s n t ∧ n≤8*J.N+4 ∧ J.Frame s t ∧
    ∀ r x, J.merged[r]?=some x → t.mem (J.dst r)=x := by
  have bg := h.big
  let a := s.put 30 0
  let b := a.put 31 0
  let c := b.put 32 0
  have ea : BEval R (.set 30 0) s 1 a := .set (by change 0< R;omega)
  have eb : BEval R (.set 31 0) a 1 b := .set (by change 0< R;omega)
  have ec : BEval R (.set 32 0) b 1 c := .set (by change 0< R;omega)
  have f : J.Frame s c := (((Job.Frame.refl s).put 30 0 (by decide) (by decide)).put 31 0
    (by decide) (by decide)).put 32 0 (by decide) (by decide)
  obtain ⟨m,t,et,mb,ft,_,res⟩ := merge_loop (i:=0) (j:=0) h J.N f
    (by simp [c,b,a,NatState.put]) (by simp [c,b,NatState.put]) (by simp [c,NatState.put])
    (by omega) (by omega) (by simp)
  refine ⟨_,_,.seq ea (.seq eb (.seq (.seq ec et) (.skip _))),by omega,ft,?_⟩
  simpa [remain,Job.merged] using res
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
variable {pts : Points} {σ R i j k w a f r : ℕ} {s t : NatState}

def slice (xs : List ℕ) (key : ℕ→ℕ) (a w : ℕ) :=
  ((xs.drop a).take w).mergeSort (leKey key)
theorem join (xs : List ℕ) (key : ℕ→ℕ) (a w : ℕ) :
    (slice xs key a w).merge (slice xs key (a+w) w) (leKey key) = slice xs key a (2*w) := by
  unfold slice
  rw [←sort_append,←List.drop_drop, two_mul, List.take_drop (i:=w) (j:=w)]
  have h := List.take_append_drop w ((xs.drop a).take (w+w))
  rw [List.take_take,min_eq_left (by omega : w≤ w+w)] at h
  rw [h]

def xkey (pts : Points) (i : ℕ) := (point pts i).1
def runX (pts : Points) (a w : ℕ) := slice (List.range pts.length) (xkey pts) a w
theorem runLen (pts : Points) (a w : ℕ) : (runX pts a w).length=min w (pts.length-a) := by
  simp [runX,slice]

def XR (pts : Points) (f a w : ℕ) (m : ℕ→ℕ) :=
  ∀ i x, (runX pts a w)[i]?=some x → m (addr f 0 0 (a+i))=x
structure Pass (pts : Points) (w f : ℕ) (s : NatState) : Prop where
  co : Coords pts s.mem
  f7 : s.mem 7=f
  w8 : s.mem 8=w
  alt : f=7 ∨ f=8
  sorted : ∀ b, XR pts f (b*w) w s.mem
def Partial (pts : Points) (w f r : ℕ) (s : NatState) :=
  ∀ b< r, XR pts (15-f) (b*(2*w)) (2*w) s.mem
def Sorted (pts : Points) (s : NatState) :=
  Coords pts s.mem ∧ (s.mem 7=7 ∨ s.mem 7=8) ∧
    ∀ i x, (xOrder pts)[i]?=some x → s.mem (addr (s.mem 7) 0 0 i)=x

def XJob (pts : Points) (f a w : ℕ) : Job where
  left i := table (reg 7) 0 0 (reg 9+i)
  right i := table (reg 7) 0 0 (reg 9+reg 10+i)
  key := table 0 0 0
  emit p x := setTable (15-reg 7) 0 0 (reg 9+p) x
  xs := runX pts a w
  ys := runX pts (a+w) w
  cmp := xkey pts
  dst i := addr (15-f) 0 0 (a+i)
theorem xNum (pts : Points) (f a w : ℕ) :
    (XJob pts f a w).N=min (2*w) (pts.length-a) := by
  change (runX pts a w).length+(runX pts (a+w) w).length=_
  rw [runLen,runLen];omega

theorem coord (hw : BoundedWords (pointWords pts) σ) (hi : i< pts.length) :
    (point pts i).1< cap σ ∧ (point pts i).2.1< cap σ := by
  have hp : point pts i∈pts := by simp [point,hi]
  have bg := big σ
  have hx := hw (point pts i).1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hp,by simp⟩))
  have hy := hw (point pts i).2.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hp,by simp⟩))
  omega

theorem xok (hw : BoundedWords (pointWords pts) σ) (pass : Pass pts w f s)
    (h9 : s.mem 9=r*(2*w)) (go : r*(2*w)< pts.length)
    (h10 : s.mem 10=min w (pts.length-r*(2*w)))
    (h11 : s.mem 11=min w (pts.length-(r*(2*w)+w))) :
    (XJob pts f (r*(2*w)) w).OK (cap σ) s := by
  let a := r*(2*w)
  let J := XJob pts f a w
  have bg := big σ;have sz := sized hw;have alt := pass.alt
  have an : a< cap σ := by unfold a;omega
  have nr : J.N< cap σ := by unfold J;rw [xNum];omega
  have inj : Function.Injective J.dst := by
    intro i j e
    simpa [J,XJob,addr,Nat.pair_eq_pair] using e
  have high : ∀ i,128≤ J.dst i := fun _=>Nat.le_add_right _ _
  have regEq {u} (fr : J.Frame s u) (i : ℕ) (lt : i<30) : u.mem i=s.mem i :=
    fr.2.2 i (.inl lt) (fun j _=>by have := high j;omega)
  have heapEq {u} (fr : J.Frame s u) (g i : ℕ) (ne : g≠15-f) : u.mem (addr g 0 0 i)=s.mem (addr g 0 0 i) :=
    fr.2.2 _ (.inr (by unfold addr;omega)) (fun j _=>by simp [J,XJob,addr,Nat.pair_eq_pair,ne])
  have basic {u} (fr : J.Frame s u) :
      Val (cap σ) u (reg 7) f ∧ Val (cap σ) u (reg 9) a :=
    ⟨readreg (by decide) ((regEq fr _ (by decide)).trans pass.f7) (by omega),
      readreg (by decide) ((regEq fr _ (by decide)).trans h9) an⟩
  have access {u} (fr : J.Frame s u) (b i x : ℕ) (ix : Expr)
      (get : (runX pts (b*w) w)[i]?=some x) (val : Val (cap σ) u ix (b*w+i)) :
      Val (cap σ) u (table (reg 7) 0 0 ix) x ∧
      Val (cap σ) u (table 0 0 0 (table (reg 7) 0 0 ix)) (xkey pts x) ∧ x< cap σ := by
    have hi : x< pts.length := by
      have mem := List.mem_iff_getElem?.mpr ⟨_,get⟩
      unfold runX slice at mem;rw [List.mem_mergeSort] at mem
      exact List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    have id := load (by omega) (basic fr).1 (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      val ((heapEq fr f _ (by omega)).trans (pass.sorted b i x get)) (by omega)
    exact ⟨id,load (by omega) (lit (i:=0) (by omega)) (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      id ((heapEq fr 0 _ (by omega)).trans (pass.co.2 x hi).1) (coord hw hi).1,by omega⟩
  have a0 : a=r*2*w := by unfold a;ring
  have a1 : a+w=(r*2+1)*w := by unfold a;ring
  refine ⟨by omega,nr,inj,high,by simpa [XJob,runLen] using h10,by simpa [XJob,runLen] using h11,?_,?_,?_⟩
  · intro u fr i x ui get
    change (runX pts a w)[i]?=some x at get
    have il := (List.getElem?_eq_some_iff.mp get).choose;rw [runLen] at il
    rw [a0] at get
    apply access fr _ _ _ _ get
    rw [←a0]
    exact (basic fr).2.add (readreg (by decide) ui (by omega))
  · intro u fr i x ui get
    change (runX pts (a+w) w)[i]?=some x at get
    have il := (List.getElem?_eq_some_iff.mp get).choose;rw [runLen] at il
    rw [a1] at get
    apply access fr _ _ _ _ get
    rw [←a1]
    have u10 : u.mem 10=w := ((regEq fr _ (by decide)).trans h10).trans (min_eq_left (by unfold a at il;omega))
    exact ((basic fr).2.add (readreg (by decide) u10 (by omega))).add (readreg (by decide) ui (by omega))
  · intro u fr i x ui ux il xr
    change i< J.N at il
    exact store (by omega) ((lit (i:=15) (by omega)).sub (basic fr).1)
      (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      ((basic fr).2.add (readreg (by decide) ui (by omega))) (readreg (by decide) ux xr)
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 5000
set_option maxHeartbeats 3800000
variable {pts : Points} {σ R i j k w a f r : ℕ} {s t : NatState}

theorem Coords.put (h : Coords pts s.mem) (i v : ℕ) (lo : 4< i) (hi : i<128) :
    Coords pts (s.put i v).mem :=
  ⟨(show (s.put i v).mem 4=s.mem 4 from Function.update_of_ne (by omega) _ _).trans h.1,
    fun j hj=> ⟨(put_heap _ _ _ _ _ _ _ hi).trans (h.2 j hj).1,(put_heap _ _ _ _ _ _ _ hi).trans (h.2 j hj).2⟩⟩

theorem Pass.put (h : Pass pts w f s) (i v : ℕ) (lo : 8< i) (hi : i<128) :
    Pass pts w f (s.put i v) := by
  refine ⟨h.co.put _ _ (by omega) hi,?_,?_,h.alt,fun b j x get=>
    (put_heap _ _ _ _ _ _ _ hi).trans (h.sorted b j x get)⟩
  · exact (show (s.put i v).mem 7=s.mem 7 from Function.update_of_ne (by omega) _ _).trans h.f7
  · exact (show (s.put i v).mem 8=s.mem 8 from Function.update_of_ne (by omega) _ _).trans h.w8

theorem Partial.put (h : Partial pts w f r s) (i v : ℕ) (hi : i<128) :
    Partial pts w f r (s.put i v) :=
  fun b hb j x get => (put_heap _ _ _ _ _ _ _ hi).trans (h b hb j x get)

theorem xafter (h : Pass pts w f s) (pr : Partial pts w f r s)
    (fr : (XJob pts f (r*(2*w)) w).Frame s t)
    (out : ∀ i x, (XJob pts f (r*(2*w)) w).merged[i]?=some x →
      t.mem (addr (15-f) 0 0 (r*(2*w)+i))=x) :
    Pass pts w f t ∧ Partial pts w f (r+1) t := by
  have alt := h.alt
  have regEq (i : ℕ) (hi : i<30) : t.mem i=s.mem i :=
    fr.2.2 i (.inl hi) (fun j _=>by simp only [XJob,addr];omega)
  have heapEq (g i : ℕ) (ne : g≠15-f) : t.mem (addr g 0 0 i)=s.mem (addr g 0 0 i) :=
    fr.2.2 _ (.inr (by unfold addr;omega)) (fun j _=>by simp [XJob,addr,Nat.pair_eq_pair,ne])
  refine ⟨⟨⟨(regEq _ (by decide)).trans h.co.1,fun i hi=>
    ⟨(heapEq _ _ (by omega)).trans (h.co.2 i hi).1,(heapEq _ _ (by omega)).trans (h.co.2 i hi).2⟩⟩,
    (regEq _ (by decide)).trans h.f7,(regEq _ (by decide)).trans h.w8,alt,
    fun b j x get=>(heapEq _ _ (by omega)).trans (h.sorted b j x get)⟩,?_⟩
  intro b hb i x get
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|lt
  · apply out
    change ((runX pts _ w).merge (runX pts _ w) (leKey (xkey pts)))[i]?=some x
    unfold runX
    rw [join]
    exact get
  · have il := (List.getElem?_eq_some_iff.mp get).choose
    rw [runLen] at il
    have prev := Nat.mul_le_mul_right (2*w) (show b+1≤ r from lt)
    rw [Nat.succ_mul] at prev
    rw [fr.2.2 _ (.inr (by unfold addr;omega)) (fun j _=>by simp [XJob,addr,Nat.pair_eq_pair];omega)]
    exact pr b lt i x get

def innerX := Cmd.whileLt (reg 9) (reg 4) (cmds [
    .set 10 (.bin .min (reg 8) (reg 4 - reg 9)),
    .set 11 (.bin .min (reg 8) (reg 4 - (reg 9 + reg 10))),
    (XJob [] 0 0 0).cmd,
    .set 9 (reg 9 + 2*reg 8)])

theorem pass_loop {s : NatState} {r : ℕ} (hw : BoundedWords (pointWords pts) σ) (pos : 0< w) (lt : w< pts.length)
    (pass : Pass pts w f s) (pr : Partial pts w f r s)
    (h9 : s.mem 9=r*(2*w)) (small : s.mem 9< cap σ) :
    ∃ n t, BEval (cap σ) innerX s n t ∧ n≤16*(pts.length-r*(2*w))+1 ∧
      t.input=s.input ∧ t.output=s.output ∧ Pass pts w f t ∧ ∀ b, XR pts (15-f) (b*(2*w)) (2*w) t.mem := by
  have bg := big σ;have sz := sized hw;have h4:=pass.co.1
  have test : (reg 9).small (cap σ) s.mem ∧ (reg 4).small (cap σ) s.mem :=
    ⟨⟨.inl (by decide),small⟩,.inl (by decide),by omega⟩
  by_cases go : r*(2*w)< pts.length
  · let a := r*(2*w)
    let u := s.put 10 (min w (pts.length-a))
    let v := u.put 11 (min w (pts.length-(a+w)))
    have eu : BEval (cap σ) (.set 10 (.bin .min (reg 8) (reg 4-reg 9))) s 1 u :=
      setreg 10 ((readreg (by decide) pass.w8 (by omega)).min
        ((readreg (by decide) h4 (by omega)).sub (readreg (by decide) h9 (by omega))))
    have pu := pass.put 10 (min w (pts.length-a)) (by decide) (by decide)
    have u9 : u.mem 9=a := by simp [u,NatState.put,h9,a]
    have u10 : u.mem 10=min w (pts.length-a) := by simp [u,NatState.put]
    have ev : BEval (cap σ) (.set 11 (.bin .min (reg 8) (reg 4-(reg 9+reg 10)))) u 1 v := by
      have eq : min w (pts.length-(a+w))=min w (pts.length-(a+min w (pts.length-a))) := by omega
      unfold v;rw [eq]
      exact setreg 11 ((readreg (by decide) pu.w8 (by omega)).min
        ((readreg (by decide) pu.co.1 (by omega)).sub ((readreg (by decide) u9 (by omega)).add
          (readreg (by decide) u10 (by omega)))))
    have pv : Pass pts w f v := pu.put _ _ (by decide) (by decide)
    have rv : Partial pts w f r v := (pr.put _ _ (by decide)).put _ _ (by decide)
    have v9 : v.mem 9=a := by simp [v,NatState.put,u9]
    have ok := xok hw pv (r:=r) v9 go (by simp [v,NatState.put,u10,a]) (by simp [v,NatState.put,a])
    obtain ⟨m,z,ez,mb,fz,out⟩ := run_merge ok
    obtain ⟨pz,rz⟩ := xafter pv rv fz out
    have z9 := (fz.reg ok 9 (by decide)).trans v9
    let d := z.put 9 (a+2*w)
    have ed : BEval (cap σ) (.set 9 (reg 9+2*reg 8)) z 1 d :=
      setreg 9 ((readreg (by decide) z9 (by omega)).add
        ((lit (i:=2) (by omega)).mul (readreg (by decide) pz.w8 (by omega))))
    have d9 : d.mem 9=(r+1)*(2*w) := by simp [d,NatState.put,a,Nat.succ_mul]
    have next : d.mem 9< cap σ := by rw [d9,Nat.succ_mul];omega
    obtain ⟨n,t,et,nb,it,ot,pt,res⟩ := pass_loop hw pos lt (pz.put 9 (a+2*w) (by decide) (by decide))
      (rz.put 9 (a+2*w) (by decide)) d9 next
    refine ⟨_,_,.more test (by change s.mem 9< s.mem 4;omega)
      (.seq eu (.seq ev (.seq ez (.seq ed (.skip _))))) et,?_,it.trans fz.1,ot.trans fz.2.1,pt,res⟩
    rw [xNum] at mb;rw [Nat.succ_mul r (2*w)] at nb;omega
  · refine ⟨_,_,.stop test (by change s.mem 4≤ s.mem 9;omega),by omega,rfl,rfl,pass,?_⟩
    intro b
    by_cases before : b< r
    · exact pr b before
    · have prev := Nat.mul_le_mul_right (2*w) (le_of_not_gt before)
      intro i x get
      have il := (List.getElem?_eq_some_iff.mp get).choose
      rw [runLen] at il;omega
termination_by pts.length-r*(2*w)
decreasing_by rw [Nat.succ_mul r (2*w)];omega
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000
variable {pts : Points} {σ w f : ℕ} {s : NatState}
def outerX := Cmd.whileLt (reg 8) (reg 4) (cmds [
  .set 9 0,innerX,.set 8 (2*reg 8),.set 7 (15-reg 7)])
theorem sort_loop {s : NatState} {w f : ℕ} (hw : BoundedWords (pointWords pts) σ) (n : ℕ)
    (pos : 0< w) (fit : w< cap σ) (pass : Pass pts w f s) (fuel : pts.length≤ w*2^n) :
    ∃ m t, BEval (cap σ) outerX s m t ∧ m≤20*(pts.length+1)*n+1 ∧
      t.input=s.input ∧ t.output=s.output ∧ Sorted pts t := by
  by_cases go : w< pts.length
  · have bg := big σ;have sz := sized hw
    have nz : n≠0 := by intro z;subst n;simp at fuel;omega
    let u := s.put 9 0
    have eu : BEval (cap σ) (.set 9 0) s 1 u := .set (by change 0< cap σ;omega)
    have pu : Pass pts w f u := pass.put _ _ (by decide) (by decide)
    obtain ⟨m,v,ev,mb,vi,vo,pv,out⟩ := pass_loop hw pos go pu (r:=0) (by intro b hb;omega)
      (by simp [u,NatState.put]) (by simp [u,NatState.put];omega)
    let z := v.put 8 (2*w)
    let t := z.put 7 (15-f)
    have alt := pv.alt
    have ez : BEval (cap σ) (.set 8 (2*reg 8)) v 1 z :=
      setreg 8 ((lit (i:=2) (by omega)).mul (readreg (by decide) pv.w8 fit))
    have z7 : z.mem 7=f := by simp [z,NatState.put,pv.f7]
    have et : BEval (cap σ) (.set 7 (15-reg 7)) z 1 t :=
      setreg 7 ((lit (i:=15) (by omega)).sub (readreg (by decide) z7 (by omega)))
    have pt : Pass pts (2*w) (15-f) t := by
      refine ⟨(pv.co.put 8 _ (by decide) (by decide)).put 7 _ (by decide) (by decide),
        by simp [t,NatState.put],by simp [t,z,NatState.put],by omega,?_⟩
      intro b j x hx
      exact (put_heap _ _ _ _ _ _ _ (by decide)).trans ((put_heap _ _ _ _ _ _ _ (by decide)).trans (out b j x hx))
    have next : pts.length≤2*w*2^(n-1) := by
      rw [show 2*w*2^(n-1)=w*2^n by
        calc
          _ = w * (2 * 2^(n-1)) := by ring
          _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤ n)]]
      exact fuel
    obtain ⟨k,r,er,kb,ri,ro,res⟩ := sort_loop hw (n-1) (by omega) (by omega) pt next
    have h8:=pass.w8;have h4:=pass.co.1
    refine ⟨_,_,.more ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 8< s.mem 4;omega) (.seq eu (.seq ev (.seq ez (.seq et (.skip _))))) er,
      ?_,ri.trans vi,ro.trans vo,res⟩
    rw [Nat.mul_sub,Nat.mul_one] at kb
    have := Nat.le_mul_of_pos_right (20*(pts.length+1)) (by omega : 0< n)
    simp only [Nat.zero_mul,Nat.sub_zero] at mb;omega
  · have bg:=big σ;have h8:=pass.w8;have h4:=pass.co.1
    refine ⟨_,_,.stop ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 4≤ s.mem 8;omega),by omega,rfl,rfl,pass.co,by rw [pass.f7];exact pass.alt,?_⟩
    intro i x get
    rw [pass.f7]
    have sorted := pass.sorted 0 i x
    simp only [runX,slice,Nat.zero_mul,List.drop_zero,Nat.zero_add,
      List.take_of_length_le (by simpa using le_of_not_gt go : (List.range pts.length).length≤ w)] at sorted
    exact sorted get
termination_by n
decreasing_by omega

theorem run_single (xs : List ℕ) (key : ℕ→ℕ) (i : ℕ) :
    slice xs key i 1 = (xs.drop i).take 1 := by
  unfold slice
  cases xs.drop i <;> simp

theorem sort_arrays (hw : BoundedWords (pointWords pts) σ) (raw : Raw pts s.mem) :
    ∃ m t, BEval (cap σ) sortX s m t ∧ m≤24*(pts.length+1)*H pts.length ∧
      t.input=s.input ∧ t.output=s.output ∧ Sorted pts t := by
  have bg := big σ
  let a := s.put 7 7
  let b := a.put 8 1
  have ea : BEval (cap σ) (.set 7 7) s 1 a := .set (by change 7< cap σ;omega)
  have eb : BEval (cap σ) (.set 8 1) a 1 b := .set (by change 1< cap σ;omega)
  have pb : Pass pts 1 7 b := by
    refine ⟨(raw.1.put 7 _ (by decide) (by decide)).put 8 _ (by decide) (by decide),
      by simp [b,a,NatState.put],by simp [b,NatState.put],.inl rfl,?_⟩
    intro j i x get
    simp only [runX,run_single,Nat.mul_one] at get ⊢
    have il := (List.getElem?_eq_some_iff.mp get).choose
    simp only [List.length_take,List.length_drop,List.length_range] at il
    have h : i=0 := by omega
    subst i
    rw [List.getElem?_take_of_lt (by decide : 0<1),List.getElem?_drop,Nat.add_zero] at get
    have eq : j=x := by simpa [List.getElem?_eq_getElem (by simp;omega : j<(List.range pts.length).length)] using get
    subst x
    rw [Nat.add_zero]
    exact (put_heap _ _ _ _ _ _ _ (by decide)).trans ((put_heap _ _ _ _ _ _ _ (by decide)).trans (raw.2 j (by omega)))
  obtain ⟨m,t,et,mb,it,ot,res⟩ := sort_loop hw (height pts.length) (by decide) (by omega) pb
    (by rw [Nat.one_mul];exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _))
  refine ⟨_,_,.seq ea (.seq eb (.seq et (.skip _))),?_,it,ot,res⟩
  unfold H; nlinarith [Nat.zero_le (pts.length * height pts.length)]
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000
variable {pts : Points} {σ R i j k l b r : ℕ} {s t u : NatState}

def allLive (pts : Points) := {i : ℕ | i< pts.length}
abbrev ids (pts : Points) (l b : ℕ) := catalog pts l b
theorem idmem (h : i∈ids pts l b) : i< pts.length := by
  unfold ids catalog at h
  rw [List.mem_mergeSort] at h
  simpa [xOrder] using List.mem_of_mem_drop (List.mem_of_mem_take h)

def CF (l b : ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧ (∀ i, i<15 ∨ 19< i ∧ i<128 → t.mem i=s.mem i) ∧
  ∀ f a c j, f<4 ∨ f>6 ∨ a≠l ∨ c≠b → t.mem (addr f a c j)=s.mem (addr f a c j)
theorem CF.refl (s : NatState) : CF l b s s := ⟨rfl,rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl⟩
theorem CF.trans (h : CF l b s t) (g : CF l b t u) : CF l b s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun i hi=>(g.2.2.1 i hi).trans (h.2.2.1 i hi),
    fun f a c j h' => (g.2.2.2 f a c j h').trans (h.2.2.2 f a c j h')⟩
theorem CF.put (s : NatState) (i v : ℕ) (lo : 15≤ i) (hi : i≤19) : CF l b s (s.put i v) :=
  ⟨rfl,rfl,fun a ha=>Function.update_of_ne (by omega) _ _,fun _ _ _ _ _=>put_heap _ _ _ _ _ _ _ (by omega)⟩
theorem CF.store (s : NatState) (f j v : ℕ) (lo : 4≤ f) (hi : f≤6) : CF l b s (s.put (addr f l b j) v) := by
  refine ⟨rfl,rfl,fun a ha=>put_reg _ _ _ _ _ _ _ (by omega),?_⟩
  intro g a c i ne
  rw [put_cell,if_neg (by omega)]

def Slots (pts : Points) (l b : ℕ) (m : ℕ→ℕ) :=
  ∀ i x, (ids pts l b)[i]?=some x → m (addr 3 l b i)=x
structure Ready (pts : Points) (l b R : ℕ) (s : NatState) : Prop where
  big : 128< R
  cap : pts.length< R
  wide : 2^l< R
  small : b< R
  n8 : s.mem 8=2^l
  n12 : s.mem 12=l
  n13 : s.mem 13=b
  n14 : s.mem 14=(ids pts l b).length
  slots : Slots pts l b s.mem

theorem Ready.frame (h : Ready pts l b R s) (f : CF l b s t) : Ready pts l b R t :=
  ⟨h.big,h.cap,h.wide,h.small,(f.2.2.1 _ (by decide)).trans h.n8,(f.2.2.1 _ (by decide)).trans h.n12,
   (f.2.2.1 _ (by decide)).trans h.n13,(f.2.2.1 _ (by decide)).trans h.n14,
   fun i x get=>(f.2.2.2 _ _ _ _ (.inl (by decide))).trans (h.slots i x get)⟩

theorem Ready.lvl (h : Ready pts l b R s) : Val R s (reg 12) l :=
  readreg (by decide) h.n12 (lt_trans (Nat.lt_two_pow_self) h.wide)
theorem Ready.blk (h : Ready pts l b R s) : Val R s (reg 13) b :=
  readreg (by decide) h.n13 h.small
theorem Ready.len (h : Ready pts l b R s) : (ids pts l b).length< R := by
  rw [len_catalog];exact lt_of_le_of_lt (min_le_left _ _) h.wide
theorem Ready.slot (h : Ready pts l b R s) {e : Expr} {x : ℕ} (v : Val R s e i)
    (get : (ids pts l b)[i]?=some x) : Val R s (table 3 (reg 12) (reg 13) e) x :=
  load h.big (lit (i:=3) (by have:=h.big;omega)) h.lvl h.blk v (h.slots _ _ get)
    ((idmem (List.mem_iff_getElem?.mpr ⟨_,get⟩)).trans h.cap)

def Threaded (pts : Points) (l b : ℕ) (s : NatState) (n : ℕ) :=
  ∀ i< n, ∀ x, (ids pts l b)[i]?=some x → s.mem (addr 4 l b x)=i ∧
    s.mem (addr 5 l b i)=nextLive (ids pts l b) (allLive pts) i
def nextCmd := Cmd.ifLt (reg 15+1) (reg 14)
  (setTable 5 (reg 12) (reg 13) (reg 15) (table 3 (reg 12) (reg 13) (reg 15+1)+1))
  (setTable 5 (reg 12) (reg 13) (reg 15) 0)
def threadLoop := Cmd.whileLt (reg 15) (reg 14) (.seq (cmds [
  setTable 4 (reg 12) (reg 13) (table 3 (reg 12) (reg 13) (reg 15)) (reg 15),nextCmd]) (incr 15))

theorem next_step (h : Ready pts l b R s) (si : s.mem 15=i) (lt : i<(ids pts l b).length) :
    BEval R nextCmd s 2 (s.put (addr 5 l b i) (nextLive (ids pts l b) (allLive pts) i)) := by
  have bg:=h.big;have len:=h.len;have n:=h.n14
  have ri := readreg (s:=s) (i:=15) (R:=R) (by decide) si (by omega)
  have ri' := ri.add (lit (i:=1) (by omega))
  have ok : (reg 15+1 : Expr).small R s.mem ∧ (reg 14).small R s.mem :=
    ⟨ri'.1,.inl (by decide),by omega⟩
  by_cases more : i+1<(ids pts l b).length
  · have get := List.getElem?_eq_getElem more
    have live : (ids pts l b)[i+1]∈allLive pts := idmem (List.getElem_mem more)
    have eq : nextLive (ids pts l b) (allLive pts) i=(ids pts l b)[i+1]+1 := by
      unfold nextLive;rw [List.drop_eq_getElem_cons more];simp only [List.find?_cons,live,decide_true,if_true,Option.map_some,Option.getD_some]
    rw [eq]
    exact .yes ok (by change s.mem 15+1< s.mem 14;omega)
      (store bg (lit (i:=5) (by omega)) h.lvl h.blk ri ((h.slot ri' get).add (lit (i:=1) (by omega))))
  · have eq : nextLive (ids pts l b) (allLive pts) i=0 := by
      unfold nextLive;rw [List.drop_eq_nil_of_le (le_of_not_gt more)];rfl
    rw [eq]
    exact .no ok (by change s.mem 14≤ s.mem 15+1;omega)
      (store bg (lit (i:=5) (by omega)) h.lvl h.blk ri (lit (i:=0) (by omega)))

theorem unique {xs : List ℕ} {x : ℕ} (nd : xs.Nodup) (h : xs[i]?=some x) (g : xs[j]?=some x) : i=j := by
  obtain ⟨_,a⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨_,b⟩ := List.getElem?_eq_some_iff.mp g
  exact (List.Nodup.getElem_inj_iff nd).mp (a.trans b.symm)

theorem thread_loop (n : ℕ) (h : Ready pts l b R s) (si : s.mem 15=i)
    (done : Threaded pts l b s i) (fuel : i+n=(ids pts l b).length) :
    ∃ t, BEval R threadLoop s (5*n+1) t ∧ CF l b s t ∧ Threaded pts l b t (ids pts l b).length := by
  induction n generalizing s i with
  | zero =>
    have len:=h.len;have n:=h.n14
    exact ⟨_,.stop ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 14≤ s.mem 15;omega),.refl _,by rw [←fuel];exact done⟩
  | succ n ih =>
    have bg:=h.big;have len:=h.len;have size:=h.n14
    have lt : i<(ids pts l b).length := by omega
    let x := (ids pts l b)[i]
    have get : (ids pts l b)[i]?=some x := List.getElem?_eq_getElem lt
    let u := s.put (addr 4 l b x) i
    let v := u.put (addr 5 l b i) (nextLive (ids pts l b) (allLive pts) i)
    let z := v.put 15 (i+1)
    have ri := readreg (s:=s) (i:=15) (R:=R) (by decide) si (by omega)
    have eu := store bg (lit (i:=4) (by omega)) h.lvl h.blk (h.slot ri get) ri
    have fu : CF l b s u := CF.store _ _ _ _ (by decide) (by decide)
    have u15 : u.mem 15=i := (put_reg _ _ _ _ _ _ _ (by decide)).trans si
    have ev := next_step (h.frame fu) u15 lt
    have fv : CF l b s v := fu.trans (CF.store _ _ _ _ (by decide) (by decide))
    have v15 : v.mem 15=i := (put_reg _ _ _ _ _ _ _ (by decide)).trans u15
    have ez : BEval R (incr 15) v 1 z :=
      setreg 15 ((readreg (by decide) v15 (by omega)).add (lit (i:=1) (by omega)))
    have fz : CF l b s z := fv.trans (CF.put _ _ _ (by decide) (by decide))
    have dz : Threaded pts l b z (i+1) := by
      intro j hj y gy
      unfold z v u
      simp only [put_heap (i:=15) _ _ _ _ _ _ (by decide)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|jl
      · subst j
        have eq := Option.some.inj (gy.symm.trans get)
        subst y
        simp [put_cell]
      · have ne : y≠x := by
          intro e;subst y
          exact (Nat.ne_of_lt jl) (unique (catalog_nodup pts l b) gy get)
        simpa [put_cell,ne,Nat.ne_of_lt jl] using done j jl y gy
    obtain ⟨t,et,ft,res⟩ := ih (h.frame fz) (by simp [z,NatState.put]) dz (by omega)
    rw [show 5*(n+1)+1=1+(1+(2+0)+1)+(5*n+1) by omega]
    exact ⟨_,.more ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 15< s.mem 14;omega) (.seq (.seq eu (.seq ev (.skip _))) ez) et,fz.trans ft,res⟩
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 2800000
variable {pts : Points} {σ R i j k l b r d : ℕ} {s t u : NatState}

def Filled (pts : Points) (l b : ℕ) (s : NatState) (k r : ℕ) :=
  Threaded pts l b s (ids pts l b).length ∧
  ∀ p q, p< k ∨ p=k ∧ q< r → q*2^p<(ids pts l b).length → s.mem (addr 6 l b (Nat.pair p q))=1

theorem Filled.put (h : Filled pts l b s k r) (i v : ℕ) (hi : i<128) : Filled pts l b (s.put i v) k r := by
  simpa only [Filled,Threaded,put_heap (i:=i) _ _ _ _ _ _ hi] using h

theorem Filled.next (h : Filled pts l b s k r) (width : d*2^k=2^l) (eq : r=d) :
    Filled pts l b s (k+1) 0 := by
  refine ⟨h.1,?_⟩
  intro p q cond lt
  apply h.2 p q _ lt
  by_cases low : p< k
  · exact .inl low
  have e : p=k := by omega
  subst p
  refine .inr ⟨rfl,?_⟩
  rw [len_catalog] at lt
  subst r;by_contra! ge
  have := Nat.mul_le_mul_right (2^k) ge;omega

def bitCmd := Cmd.ifLt (reg 19*reg 17) (reg 14)
  (setTable 6 (reg 12) (reg 13) (.bin .pair (reg 16) (reg 19)) 1) .skip
def bitLoop := Cmd.whileLt (reg 19) (reg 18) (.seq bitCmd (incr 19))
def levels := Cmd.whileLt 0 (reg 18) (cmds [forUp 19 0 (reg 18) bitCmd,
      incr 16, .set 17 (2*reg 17), .set 18 (reg 18/2)])

structure Row (k d : ℕ) (s : NatState) : Prop where
  n16 : s.mem 16=k
  n17 : s.mem 17=2^k
  n18 : s.mem 18=d
theorem Row.put (h : Row k d s) (v : ℕ) : Row k d (s.put 19 v) := by
  exact ⟨by simp [NatState.put,h.n16],by simp [NatState.put,h.n17],by simp [NatState.put,h.n18]⟩

theorem bit_step (h : Ready pts l b R s) (row : Row k d s) (si : s.mem 19=r)
    (ok : Filled pts l b s k r) (kl : k≤ l) (lt : r< d) (fit : d< R) :
    ∃ n t, BEval R bitCmd s n t ∧ n≤2 ∧ CF l b s t ∧ Row k d t ∧ t.mem 19=r ∧ Filled pts l b t k (r+1) := by
  have bg:=h.big
  have pw := (Nat.pow_le_pow_right (by decide : 0<2) kl).trans_lt h.wide
  have r19 := readreg (s:=s) (R:=R) (i:=19) (by decide) si (by omega)
  have r17 := readreg (s:=s) (R:=R) (i:=17) (by decide) row.n17 pw
  have r16 := readreg (s:=s) (R:=R) (i:=16) (by decide) row.n16 ((Nat.lt_two_pow_self).trans pw)
  have tst : (reg 19*reg 17 : Expr).small R s.mem ∧ (reg 14).small R s.mem :=
    ⟨(r19.mul r17).1,.inl (by decide),h.n14.trans_lt h.len⟩
  by_cases real : r*2^k<(ids pts l b).length
  · let u := s.put (addr 6 l b (Nat.pair k r)) 1
    have ev := store bg (lit (i:=6) (by omega)) h.lvl h.blk (r16.pair r19) (lit (i:=1) (by omega))
    have same (i : ℕ) (hi : i<128) : u.mem i=s.mem i := put_reg _ _ _ _ _ _ _ hi
    refine ⟨_,u,.yes tst (by change s.mem 19*s.mem 17< s.mem 14;rw [si,row.n17,h.n14];exact real) ev,by decide,
      CF.store _ _ _ _ (by decide) (by decide),
      ⟨(same _ (by decide)).trans row.n16,(same _ (by decide)).trans row.n17,(same _ (by decide)).trans row.n18⟩,
      (same _ (by decide)).trans si,?_,?_⟩
    · intro i hi x get
      simpa [u,put_cell] using ok.1 i hi x get
    · intro p q cond hq
      unfold u;rw [put_cell]
      by_cases e : p=k ∧ q=r
      · simp [e.1,e.2]
      · rw [if_neg (by simp [Nat.pair_eq_pair,e])]
        exact ok.2 _ _ (by omega) hq
  · refine ⟨_,_,.no tst (by change s.mem 14≤ s.mem 19*s.mem 17;rw [si,row.n17,h.n14];omega) (.skip _),
      by decide,.refl _,row,si,ok.1,?_⟩
    intro p q cond hq
    have ne : ¬(p=k ∧ q=r) := by rintro ⟨rfl,rfl⟩;contradiction
    exact ok.2 _ _ (by omega) hq

theorem bit_loop (n : ℕ) (h : Ready pts l b R s) (row : Row k d s) (si : s.mem 19=r)
    (ok : Filled pts l b s k r) (kl : k≤ l) (width : d*2^k=2^l) (fit : d< R) (fuel : r+n=d) :
    ∃ m t, BEval R bitLoop s m t ∧ m≤4*n+1 ∧ CF l b s t ∧ Row k d t ∧ Filled pts l b t (k+1) 0 := by
  induction n generalizing r s with
  | zero =>
    have n18:=row.n18
    exact ⟨_,_,.stop ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 18≤ s.mem 19;omega),by decide,.refl _,row,ok.next width (by omega)⟩
  | succ n ih =>
    have bg:=h.big;have n18:=row.n18
    obtain ⟨m,u,eu,mb,fu,ru,ui,ou⟩ := bit_step h row si ok kl (by omega) fit
    have ev : BEval R (incr 19) u 1 (u.put 19 (r+1)) :=
      setreg 19 ((readreg (by decide) ui (by omega)).add (lit (i:=1) (by omega)))
    have fv : CF l b s (u.put 19 (r+1)) := fu.trans (CF.put _ _ _ (by decide) (by decide))
    obtain ⟨j,t,et,jb,ft,rt,res⟩ := ih (h.frame fv) (ru.put (r+1)) (by simp [NatState.put])
      (ou.put _ _ (by decide)) (by omega)
    exact ⟨_,_,.more ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
      (by change s.mem 19< s.mem 18;omega) (.seq eu ev) et,by omega,fv.trans ft,rt,res⟩
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
variable {pts : Points} {R l b : ℕ} {s t u : NatState}

theorem levels_run {d k : ℕ} {s : NatState}
    (h : Ready pts l b R s) (row : Row k d s) (ok : Filled pts l b s k 0)
    (size : k=l+1 ∧ d=0 ∨ k≤ l ∧ d=2^(l-k)) :
    ∃ m t, BEval R levels s m t ∧ m≤24*d+1 ∧ CF l b s t ∧ Filled pts l b t (l+1) 0 := by
  have bg:=h.big;have n18:=row.n18
  rcases size with ⟨rfl',zero⟩|⟨kl,pw⟩
  · subst k d
    exact ⟨_,_,.stop ⟨by change 0< R;omega,.inl (by decide),by omega⟩
      (by change s.mem 18≤0;omega),by omega,.refl _,ok⟩
  · have width : d*2^k=2^l := by rw [pw,←pow_add,Nat.sub_add_cancel kl]
    have fit : d< R := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)).trans_lt (width.trans_lt h.wide)
    have dp : 0< d := by rw [pw];positivity
    let a := s.put 19 0
    have ea : BEval R (.set 19 0) s 1 a := .set (by change 0< R;omega)
    have fa : CF l b s a := CF.put _ _ _ (by decide) (by decide)
    obtain ⟨m,u,eu,mb,fu,ru,ou⟩ := bit_loop d (h.frame fa) (row.put 0) (r:=0)
      (by simp [a,NatState.put]) (ok.put _ _ (by decide)) kl width fit (Nat.zero_add _)
    let v := u.put 16 (k+1)
    let w := v.put 17 (2^(k+1))
    let z := w.put 18 (d/2)
    have kr := (Nat.pow_le_pow_right (by decide : 0<2) kl).trans_lt h.wide
    have ev : BEval R (incr 16) u 1 v :=
      setreg 16 ((readreg (by decide) ru.n16 ((Nat.lt_two_pow_self).trans kr)).add (lit (i:=1) (by omega)))
    have v17 : v.mem 17=2^k := by simp [v,NatState.put,ru.n17]
    have ew : BEval R (.set 17 (2*reg 17)) v 1 w := by
      unfold w;rw [pow_succ']
      exact setreg 17 ((lit (i:=2) (by omega)).mul (readreg (by decide) v17 kr))
    have w18 : w.mem 18=d := by simp [w,v,NatState.put,ru.n18]
    have ez : BEval R (.set 18 (reg 18/2)) w 1 z :=
      setreg 18 ((readreg (by decide) w18 fit).div (lit (i:=2) (by omega)))
    have fz : CF l b s z := (((fa.trans fu).trans (CF.put _ 16 _ (by decide) (by decide))).trans
      (CF.put _ 17 _ (by decide) (by decide))).trans (CF.put _ 18 _ (by decide) (by decide))
    have rz : Row (k+1) (d/2) z := by constructor <;> simp [z,w,v,NatState.put]
    have oz : Filled pts l b z (k+1) 0 :=
      ((ou.put 16 _ (by decide)).put 17 _ (by decide)).put 18 _ (by decide)
    have next : k+1=l+1 ∧ d/2=0 ∨ k+1≤ l ∧ d/2=2^(l-(k+1)) := by
      by_cases eq : k=l
      · subst k;simp [pw]
      · refine .inr ⟨by omega,?_⟩
        rw [pw,show l-k=l-(k+1)+1 by omega,pow_succ];omega
    obtain ⟨n,t,et,nb,ft,res⟩ := levels_run (h.frame fz) rz oz next
    exact ⟨_,_,.more ⟨by change 0< R;omega,.inl (by decide),by omega⟩
      (by change 0< s.mem 18;omega) (.seq (.seq ea eu) (.seq ev (.seq ew (.seq ez (.skip _))))) et,
      by omega,fz.trans ft,res⟩
termination_by d
decreasing_by omega

def Complete (pts : Points) (l b : ℕ) (m : ℕ→ℕ) :=
  (∀ i x, (ids pts l b)[i]?=some x → m (addr 3 l b i)=x ∧ m (addr 4 l b x)=i ∧
    (x∈allLive pts → m (addr 5 l b i)=nextLive (ids pts l b) (allLive pts) i)) ∧
  ∀ k≤ l, ∀ r, r*2^k<(ids pts l b).length → m (addr 6 l b (Nat.pair k r))=occupied (ids pts l b) (allLive pts) k r

theorem Complete.frame (h : Complete pts l b s.mem)
    (eq : ∀ f i, 3≤ f → f≤6 → t.mem (addr f l b i)=s.mem (addr f l b i)) :
    Complete pts l b t.mem := by
  unfold Complete
  simp only [eq 3 _ (by decide) (by decide),eq 4 _ (by decide) (by decide),
    eq 5 _ (by decide) (by decide),eq 6 _ (by decide) (by decide)]
  exact h

theorem init_catalog (h : Ready pts l b R s) :
    ∃ n t, BEval R initializeCatalog s n t ∧ n≤36*2^l ∧ CF l b s t ∧ Complete pts l b t.mem := by
  have bg:=h.big
  let x := s.put 15 0
  have ex : BEval R (.set 15 0) s 1 x := .set (by change 0< R;omega)
  have fx : CF l b s x := CF.put _ _ _ (by decide) (by decide)
  obtain ⟨u,eu,fu,th⟩ := thread_loop (ids pts l b).length (h.frame fx) (i:=0)
    (by simp [x,NatState.put]) (by intro i hi;omega) (Nat.zero_add _)
  let a := u.put 16 0
  let v := a.put 17 1
  let w := v.put 18 (2^l)
  have ea : BEval R (.set 16 0) u 1 a := .set (by change 0< R;omega)
  have ev : BEval R (.set 17 1) a 1 v := .set (by change 1< R;omega)
  have fv : CF l b s v := ((fx.trans fu).trans (CF.put _ 16 _ (by decide) (by decide))).trans
    (CF.put _ 17 _ (by decide) (by decide))
  have ew : BEval R (.set 18 (reg 8)) v 1 w := setreg _ (readreg (by decide) (h.frame fv).n8 h.wide)
  have fw : CF l b s w := fv.trans (CF.put _ _ _ (by decide) (by decide))
  have rw' : Row 0 (2^l) w := by constructor <;> simp [w,v,a,NatState.put]
  have ou : Filled pts l b u 0 0 := ⟨th,by intro p q cond;omega⟩
  have ow : Filled pts l b w 0 0 := ((ou.put 16 _ (by decide)).put 17 _ (by decide)).put 18 _ (by decide)
  obtain ⟨n,t,et,nb,ft,res⟩ := levels_run (h.frame fw) rw' ow (.inr ⟨by omega,by simp⟩)
  have f := fw.trans ft
  refine ⟨_,_,.seq (.seq ex eu) (.seq ea (.seq ev (.seq ew (.seq et (.skip _))))),?_,f,?_,?_⟩
  · have len := len_catalog pts l b
    have := Nat.two_pow_pos l;unfold ids;omega
  · intro i y get
    have p := res.1 i (List.getElem?_eq_some_iff.mp get).choose y get
    exact ⟨(h.frame f).slots _ _ get,p.1,fun _=>p.2⟩
  · intro k hk r hr
    rw [res.2 k r (.inl (by omega)) hr,occupied,if_pos]
    refine ⟨(ids pts l b)[r*2^k],?_,idmem (List.getElem_mem hr)⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨0,by rw [List.getElem?_take_of_lt (Nat.two_pow_pos k),List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hr]⟩
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
open Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
variable {pts : Points} {σ R l b j a i : ℕ} {s t u : NatState}

structure Records (pts : Points) (l b : ℕ) (s : NatState) : Prop where
  sorted : Sorted pts s
  inv : ∀ r x, (xOrder pts)[r]?=some x → 0< l ∨ r< b → s.mem (addr 2 0 0 x)=r
  done : ∀ a j, a< l ∨ a=l ∧ j< b → j*2^a< pts.length → Complete pts a j s.mem

theorem moveSorted (h : Sorted pts s)
    (r4 : t.mem 4=s.mem 4) (r7 : t.mem 7=s.mem 7)
    (eq : ∀ f i, f<2 ∨ 7≤ f → t.mem (addr f 0 0 i)=s.mem (addr f 0 0 i)) : Sorted pts t := by
  refine ⟨⟨r4.trans h.1.1,fun j hj=>
    ⟨(eq _ _ (by decide)).trans (h.1.2 j hj).1,(eq _ _ (by decide)).trans (h.1.2 j hj).2⟩⟩,?_,?_⟩
  · rw [r7];exact h.2.1
  · intro j x get
    have alt:=h.2.1
    rw [r7,eq _ _ (by omega)]
    exact h.2.2 j x get

theorem Records.move (h : Records pts l b s)
    (r4 : t.mem 4=s.mem 4) (r7 : t.mem 7=s.mem 7)
    (eq : ∀ f a j i, f<3 ∨ 7≤ f ∨ a≠l ∨ j≠b → t.mem (addr f a j i)=s.mem (addr f a j i)) :
    Records pts l b t := by
  refine ⟨moveSorted h.sorted r4 r7 (fun f i e=>eq _ _ _ _ (by omega)),
    fun r x hx e => (eq _ _ _ _ (by omega)).trans (h.inv r x hx e),?_⟩
  intro a j before lt
  exact (h.done a j before lt).frame (s:=s) (t:=t) (fun f i _ _=>eq _ _ _ _ (by omega))

theorem Records.put (h : Records pts l b s) (i v : ℕ) (lo : 7< i) (hi : i<128) :
    Records pts l b (s.put i v) :=
  h.move (Function.update_of_ne (by omega) _ _) (Function.update_of_ne (by omega) _ _)
    (fun _ _ _ _ _=>put_heap _ _ _ _ _ _ _ hi)

theorem Records.finish (h : Records pts l b s) (stop : pts.length≤ b*2^l) :
    Records pts (l+1) 0 s := by
  refine ⟨h.sorted,?_,?_⟩
  · intro r x get _
    have rl := (List.getElem?_eq_some_iff.mp get).choose
    simp [xOrder] at rl
    apply h.inv _ _ get
    by_cases z : l=0
    · subst l;simp at stop;omega
    · omega
  · intro a j before lt
    apply h.done _ _ _ lt
    by_cases low : a< l
    · exact .inl low
    have e : a=l := by omega
    subst a
    refine .inr ⟨rfl,?_⟩
    by_contra! ge
    have := Nat.mul_le_mul_right (2^l) ge;omega

structure Frame (s t : NatState) : Prop where
  inp : t.input=s.input
  out : t.output=s.output
  reg : ∀ i, i=8 ∨ i=9 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=21 → t.mem i=s.mem i
theorem Frame.trans (h : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨g.inp.trans h.inp,g.out.trans h.out,fun j hj=>(g.reg _ hj).trans (h.reg _ hj)⟩
theorem Frame.put (s : NatState) (i v : ℕ) (ne : i=10 ∨ i=11 ∨ i=20) : Frame s (s.put i v) :=
  ⟨rfl,rfl,fun j hj=>Function.update_of_ne (by omega) _ _⟩
theorem Frame.store (s : NatState) (f a j i v : ℕ) : Frame s (s.put (addr f a j i) v) :=
  ⟨rfl,rfl,fun _ hj=>put_reg _ _ _ _ _ _ _ (by omega)⟩
theorem CF.keep (h : CF l b s t) : Frame s t := ⟨h.1,h.2.1,fun _ hj=>h.2.2.1 _ (by omega)⟩

def After (pts : Points) (l b : ℕ) (s : NatState) :=
  Records pts l b s ∧ Slots pts l b s.mem ∧
    ∀ r x, (xOrder pts)[r]?=some x → 0< l ∨ r< b+1 → s.mem (addr 2 0 0 x)=r

theorem advance (h : After pts l b s) (fr : CF l b s t) (res : Complete pts l b t.mem) :
    Records pts l (b+1) t := by
  have old := h.1.move (t:=t) (fr.2.2.1 _ (by decide))
    (fr.2.2.1 _ (by decide)) (fun f a j i e=>fr.2.2.2 _ _ _ _ (by omega))
  refine ⟨old.sorted,fun r x get e=>(fr.2.2.2 _ _ _ _ (by omega)).trans (h.2.2 r x get e),?_⟩
  intro a j before lt
  by_cases eq : a=l ∧ j=b
  · rw [eq.1,eq.2];exact res
  · exact old.done a j (by omega) lt

def leaf := cmds [
    .set 20 (table (reg 7) 0 0 (reg 9)),
    setTable 2 0 0 (reg 20) (reg 9),
    setTable 3 0 (reg 13) 0 (reg 20)]
theorem leaf_run (hw : BoundedWords (pointWords pts) σ) (h : Records pts 0 b s)
    (go : b< pts.length) (h9 : s.mem 9=b) (h13 : s.mem 13=b) :
    ∃ t, BEval (cap σ) leaf s 3 t ∧ Frame s t ∧ After pts 0 b t := by
  have bg:=big σ;have sz:=sized hw;have alt:=h.sorted.2.1
  have lt : b<(xOrder pts).length := by simpa [xOrder] using go
  let x := (xOrder pts)[b]
  have get : (xOrder pts)[b]?=some x := List.getElem?_eq_getElem lt
  have xl : x< pts.length := by
    have mem := List.mem_iff_getElem?.mpr ⟨_,get⟩
    simpa [xOrder] using mem
  let a := s.put 20 x
  let u := a.put (addr 2 0 0 x) b
  let t := u.put (addr 3 0 b 0) x
  have ea : BEval (cap σ) (.set 20 (table (reg 7) 0 0 (reg 9))) s 1 a :=
    setreg _ (load (by omega) (readreg (by decide) rfl (by omega)) (lit (i:=0) (by omega))
      (lit (i:=0) (by omega)) (readreg (by decide) h9 (by omega)) (h.sorted.2.2 _ _ get) (by omega))
  have fa : Frame s a := Frame.put _ _ _ (by decide)
  have a20 : a.mem 20=x := by simp [a,NatState.put]
  have eu := store (R:=cap σ) (by omega) (lit (i:=2) (by omega)) (lit (i:=0) (by omega))
    (lit (i:=0) (by omega)) (readreg (by decide) a20 (by omega))
    (readreg (by decide) ((fa.reg 9 (by decide)).trans h9) (by omega))
  have fu : Frame s u := fa.trans (Frame.store _ _ _ _ _ _)
  have u20 : u.mem 20=x := (put_reg _ _ _ _ _ _ _ (by decide)).trans a20
  have et := store (R:=cap σ) (by omega) (lit (i:=3) (by omega)) (lit (i:=0) (by omega))
    (readreg (by decide) ((fu.reg 13 (by decide)).trans h13) (by omega))
    (lit (i:=0) (by omega)) (readreg (by decide) u20 (by omega))
  have ft : Frame s t := fu.trans (Frame.store _ _ _ _ _ _)
  have old : Records pts 0 b a := h.put _ _ (by decide) (by decide)
  have sorted : Sorted pts t := moveSorted old.sorted
    ((put_reg _ _ _ _ _ _ _ (by decide)).trans (put_reg _ _ _ _ _ _ _ (by decide)))
    ((put_reg _ _ _ _ _ _ _ (by decide)).trans (put_reg _ _ _ _ _ _ _ (by decide)))
    (by intro f i e;simp [t,u,put_cell,show f≠2 by omega,show f≠3 by omega])
  have inv : ∀ r y, (xOrder pts)[r]?=some y → 0<0 ∨ r< b+1 → t.mem (addr 2 0 0 y)=r := by
    intro r y gy cond
    by_cases e : y=x
    · subst y
      have eq := unique (xs:=xOrder pts) (by simp [xOrder,List.nodup_range]) gy get
      simp [t,u,put_cell,eq]
    · have ne : r≠b := by intro eq;subst r;exact e (Option.some.inj (gy.symm.trans get))
      simpa [t,u,put_cell,e] using old.inv r y gy (by omega)
  refine ⟨t,.seq ea (.seq eu (.seq et (.skip _))),ft,⟨sorted,fun r y g e=>inv r y g (by omega),?_⟩,?_,inv⟩
  · intro l j prev jl
    exact (old.done l j prev jl).frame (s:=a) (t:=t) (by
      intro f i lo hi
      have ne : j≠b := by omega
      simp [t,u,put_cell,ne,show f≠2 by omega])
  · intro i y gy
    have eq : ids pts 0 b=[x] := by
      change slice (xOrder pts) (fun z=>(point pts z).2.1) (b*2^0) (2^0)=[x]
      rw [pow_zero,mul_one,run_single,List.drop_eq_getElem_cons lt];rfl
    rw [eq] at gy
    cases i with
    | zero =>
      have e : y=x := (Option.some.inj gy).symm
      simp [t,put_cell,e]
    | succ i => simp at gy
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
variable {pts : Points} {σ l b : ℕ} {s t : NatState}
def ykey (pts : Points) (i : ℕ) := (point pts i).2.1
def YJob (pts : Points) (l b : ℕ) : Job where
  left := table 3 (reg 12-1) (2*reg 13)
  right := table 3 (reg 12-1) (2*reg 13+1)
  key := table 1 0 0
  emit i x := setTable 3 (reg 12) (reg 13) i x
  xs := ids pts l (2*b)
  ys := ids pts l (2*b+1)
  cmp := ykey pts
  dst i := addr 3 (l+1) b i
def parent := cmds [
    .set 10 (.bin .min (reg 14) (reg 8/2)),
    .set 11 (reg 14-reg 10),
    (YJob [] 0 0).cmd]
theorem yjoin (pts : Points) (l b : ℕ) : (YJob pts l b).merged=ids pts (l+1) b := by
  change (slice (xOrder pts) (ykey pts) (2*b*2^l) (2^l)).merge
    (slice (xOrder pts) (ykey pts) ((2*b+1)*2^l) (2^l)) (leKey (ykey pts)) =
    slice (xOrder pts) (ykey pts) (b*2^(l+1)) (2^(l+1))
  rw [Nat.succ_mul (2*b) (2^l),join,pow_succ',show b*(2*2^l)=2*b*2^l by ring]
theorem ynum (pts : Points) (l b : ℕ) :
    (YJob pts l b).N=(ids pts (l+1) b).length := by
  rw [←yjoin,Job.merged,List.length_merge];rfl

theorem yok (hw : BoundedWords (pointWords pts) σ) (h : Records pts (l+1) b s)
    (pw : 2^(l+1)< cap σ) (bl : b< cap σ)
    (h12 : s.mem 12=l+1) (h13 : s.mem 13=b)
    (h10 : s.mem 10=(ids pts l (2*b)).length) (h11 : s.mem 11=(ids pts l (2*b+1)).length) :
    (YJob pts l b).OK (cap σ) s := by
  let J := YJob pts l b
  have bg:=big σ;have sz:=sized hw
  have nr : J.N< cap σ := by unfold J;rw [ynum,len_catalog];omega
  have inj : Function.Injective J.dst := by intro i j e;simpa [J,YJob,addr,Nat.pair_eq_pair] using e
  have high : ∀ i,128≤ J.dst i := fun _=>Nat.le_add_right _ _
  have regEq {u} (fr : J.Frame s u) (i : ℕ) (lt : i<30) : u.mem i=s.mem i :=
    fr.2.2 i (.inl lt) (fun j _=>by have := high j;omega)
  have heapEq {u} (fr : J.Frame s u) (g a c i : ℕ) (ne : g≠3 ∨ a≠l+1) :
      u.mem (addr g a c i)=s.mem (addr g a c i) :=
    fr.2.2 _ (.inr (by unfold addr;omega)) (fun j _=>by
      intro e;simp [J,YJob,addr,Nat.add_left_cancel_iff,Nat.pair_eq_pair] at e;omega)
  have lvl {u} (fr : J.Frame s u) : Val (cap σ) u (reg 12) (l+1) :=
    readreg (by decide) ((regEq fr _ (by decide)).trans h12) ((Nat.lt_two_pow_self).trans pw)
  have blk {u} (fr : J.Frame s u) : Val (cap σ) u (reg 13) b :=
    readreg (by decide) ((regEq fr _ (by decide)).trans h13) bl
  have access {u} (fr : J.Frame s u) (j i x : ℕ) (ix e : Expr)
      (get : (ids pts l j)[i]?=some x) (val : Val (cap σ) u ix j) (vi : Val (cap σ) u e i) :
      Val (cap σ) u (table 3 (reg 12-1) ix e) x ∧
      Val (cap σ) u (table 1 0 0 (table 3 (reg 12-1) ix e)) (ykey pts x) ∧ x< cap σ := by
    have hi := idmem (List.mem_iff_getElem?.mpr ⟨_,get⟩)
    have il := (List.getElem?_eq_some_iff.mp get).choose;rw [len_catalog] at il
    have cat := h.done l j (.inl (by omega)) (by omega)
    have id := load (by omega) (lit (i:=3) (by omega)) ((lvl fr).sub (lit (i:=1) (by omega))) val vi
      ((heapEq fr 3 l j i (by omega)).trans (cat.1 i x get).1) (by omega)
    exact ⟨id,load (by omega) (lit (i:=1) (by omega)) (lit (i:=0) (by omega)) (lit (i:=0) (by omega))
      id ((heapEq fr 1 0 0 x (by omega)).trans (h.sorted.1.2 x hi).2) (coord hw hi).2,by omega⟩
  refine ⟨by omega,nr,inj,high,h10,h11,?_,?_,?_⟩
  · intro u fr i x ui get
    change (ids pts l (2*b))[i]?=some x at get
    have il := (List.getElem?_eq_some_iff.mp get).choose;rw [len_catalog] at il
    exact access fr _ _ _ _ _ get ((lit (i:=2) (by omega)).mul (blk fr)) (readreg (by decide) ui (by omega))
  · intro u fr i x ui get
    change (ids pts l (2*b+1))[i]?=some x at get
    have il := (List.getElem?_eq_some_iff.mp get).choose;rw [len_catalog] at il
    exact access fr _ _ _ _ _ get (((lit (i:=2) (by omega)).mul (blk fr)).add (lit (i:=1) (by omega)))
      (readreg (by decide) ui (by omega))
  · intro u fr i x ui ux il xr
    change i< J.N at il
    exact store (by omega) (lit (i:=3) (by omega)) (lvl fr) (blk fr)
      (readreg (by decide) ui (by omega)) (readreg (by decide) ux xr)

theorem parent_run (hw : BoundedWords (pointWords pts) σ) (h : Records pts (l+1) b s)
    (pw : 2^(l+1)< cap σ) (bl : b< cap σ)
    (h8 : s.mem 8=2^(l+1)) (h12 : s.mem 12=l+1) (h13 : s.mem 13=b)
    (h14 : s.mem 14=(ids pts (l+1) b).length) :
    ∃ n t, BEval (cap σ) parent s n t ∧ n≤8*2^(l+1)+6 ∧ Frame s t ∧ After pts (l+1) b t := by
  have bg:=big σ
  have len : (ids pts (l+1) b).length< cap σ := by rw [len_catalog];omega
  have total : (ids pts (l+1) b).length=(ids pts l (2*b)).length+(ids pts l (2*b+1)).length :=
    (ynum pts l b).symm
  let a := s.put 10 (ids pts l (2*b)).length
  let u := a.put 11 (ids pts l (2*b+1)).length
  have ea : BEval (cap σ) (.set 10 (.bin .min (reg 14) (reg 8/2))) s 1 a := by
    have eq : (ids pts l (2*b)).length=min (ids pts (l+1) b).length (2^(l+1)/2) := by
      rw [len_catalog,len_catalog,show b*2^(l+1)=2*b*2^l by ring,pow_succ];omega
    unfold a;rw [eq]
    exact setreg 10 ((readreg (by decide) h14 len).min ((readreg (by decide) h8 pw).div (lit (i:=2) (by omega))))
  have fa : Frame s a := Frame.put _ _ _ (by decide)
  have a10 : a.mem 10=(ids pts l (2*b)).length := by simp [a,NatState.put]
  have eu : BEval (cap σ) (.set 11 (reg 14-reg 10)) a 1 u := by
    have eq : (ids pts l (2*b+1)).length=(ids pts (l+1) b).length-(ids pts l (2*b)).length := by omega
    unfold u;rw [eq]
    exact setreg 11 ((readreg (by decide) ((fa.reg _ (by decide)).trans h14) len).sub
      (readreg (by decide) a10 (by omega)))
  have fu : Frame s u := fa.trans (Frame.put _ _ _ (by decide))
  have hu : Records pts (l+1) b u := (h.put 10 _ (by decide) (by decide)).put 11 _ (by decide) (by decide)
  have ok := yok hw hu pw bl ((fu.reg _ (by decide)).trans h12) ((fu.reg _ (by decide)).trans h13)
    (by simp [u,NatState.put,a10]) (by simp [u,NatState.put])
  obtain ⟨n,t,et,nb,ft,out⟩ := run_merge ok
  have final : Records pts (l+1) b t := hu.move (ft.reg ok _ (by decide)) (ft.reg ok _ (by decide)) (by
    intro f a c i ne
    apply ft.2.2 _ (.inr (by unfold addr;omega))
    intro j _
    intro e;simp [YJob,addr,Nat.add_left_cancel_iff,Nat.pair_eq_pair] at e;omega)
  refine ⟨_,_,.seq ea (.seq eu (.seq et (.skip _))),?_,
    fu.trans ⟨ft.1,ft.2.1,fun _ hr=>ft.reg ok _ (by omega)⟩,
    final,?_,fun r x g _=> final.inv r x g (.inl (by omega))⟩
  · rw [ynum,len_catalog] at nb;omega
  · rw [yjoin] at out;exact out
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 6000
set_option maxHeartbeats 3800000
variable {pts : Points} {σ l b : ℕ} {s t : NatState}

def fill := Cmd.ifLt (reg 12) 1 leaf parent
def blocks := Cmd.whileLt (reg 9) (reg 4) (cmds [
  .set 14 (.bin .min (reg 8) (reg 4-reg 9)),fill,initializeCatalog,
  .set 9 (reg 9+reg 8),incr 13])

theorem fill_run (hw : BoundedWords (pointWords pts) σ) (h : Records pts l b s)
    (pw : 2^l< cap σ) (go : b*2^l< pts.length)
    (h8 : s.mem 8=2^l) (h9 : s.mem 9=b*2^l) (h12 : s.mem 12=l) (h13 : s.mem 13=b)
    (h14 : s.mem 14=(ids pts l b).length) :
    ∃ n t, BEval (cap σ) fill s n t ∧ n≤8*2^l+7 ∧ Frame s t ∧ After pts l b t := by
  have bg:=big σ;have sz:=sized hw
  have bl := Nat.le_mul_of_pos_right b (Nat.two_pow_pos l)
  have lr := Nat.lt_two_pow_self (n:=l)
  have tst : (reg 12).small (cap σ) s.mem ∧ (1:Expr).small (cap σ) s.mem :=
    ⟨⟨.inl (by decide),by omega⟩,by change 1< cap σ;omega⟩
  cases l with
  | zero =>
    simp only [pow_zero,mul_one] at h9 go
    obtain ⟨t,et,ft,ht⟩ := leaf_run hw h go h9 h13
    exact ⟨_,_,.yes tst (by change s.mem 12<1;omega) et,by decide,ft,ht⟩
  | succ l =>
    obtain ⟨m,t,et,mb,ft,ht⟩ := parent_run hw h pw (by omega) h8 h12 h13 h14
    exact ⟨_,_,.no tst (by change 1≤ s.mem 12;omega) et,by omega,ft,ht⟩

theorem blocks_run {s : NatState} {b : ℕ} (hw : BoundedWords (pointWords pts) σ)
    (h : Records pts l b s) (width : 2^l≤2*(pts.length+1)) (small : s.mem 9< cap σ)
    (h8 : s.mem 8=2^l) (h9 : s.mem 9=b*2^l) (h12 : s.mem 12=l) (h13 : s.mem 13=b) :
    ∃ n t, BEval (cap σ) blocks s n t ∧ n≤56*(pts.length+2^l-b*2^l)+1 ∧
    t.input=s.input ∧ t.output=s.output ∧ t.mem 8=2^l ∧ t.mem 12=l ∧ t.mem 21=s.mem 21 ∧
    Records pts (l+1) 0 t := by
  have bg:=big σ;have sz:=sized hw
  have h4:=h.sorted.1.1
  have pos := Nat.two_pow_pos l
  have bl := Nat.le_mul_of_pos_right b pos
  have tst : (reg 9).small (cap σ) s.mem ∧ (reg 4).small (cap σ) s.mem :=
    ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  by_cases go : b*2^l< pts.length
  · let u := s.put 14 (ids pts l b).length
    have eu : BEval (cap σ) (.set 14 (.bin .min (reg 8) (reg 4-reg 9))) s 1 u := by
      unfold u;rw [len_catalog]
      exact setreg _ ((readreg (by decide) h8 (by omega)).min
        ((readreg (by decide) h4 (by omega)).sub (readreg (by decide) h9 (by omega))))
    have hu : Records pts l b u := h.put _ _ (by decide) (by decide)
    have u8 : u.mem 8=2^l := by simp [u,NatState.put,h8]
    have u9 : u.mem 9=b*2^l := by simp [u,NatState.put,h9]
    have u12 : u.mem 12=l := by simp [u,NatState.put,h12]
    have u13 : u.mem 13=b := by simp [u,NatState.put,h13]
    have u14 : u.mem 14=(ids pts l b).length := by simp [u,NatState.put]
    have u21 : u.mem 21=s.mem 21 := by simp [u,NatState.put]
    obtain ⟨m,v,ev,mb,fv,hv⟩ := fill_run hw hu (by omega) go u8 u9 u12 u13 u14
    have ready : Ready pts l b (cap σ) v :=
      ⟨by omega,by omega,by omega,by omega,(fv.reg _ (by decide)).trans u8,
       (fv.reg _ (by decide)).trans u12,(fv.reg _ (by decide)).trans u13,(fv.reg _ (by decide)).trans u14,hv.2.1⟩
    obtain ⟨k,z,ez,kb,fz,cz⟩ := init_catalog ready
    have hz := advance hv fz cz
    have f := fv.trans fz.keep
    have z9 := (f.reg _ (by decide)).trans u9
    have z8 := (f.reg _ (by decide)).trans u8
    have z12 := (f.reg _ (by decide)).trans u12
    have z13 := (f.reg _ (by decide)).trans u13
    have z21 := (f.reg _ (by decide)).trans u21
    let a := z.put 9 (b*2^l+2^l)
    let d := a.put 13 (b+1)
    have ea : BEval (cap σ) (.set 9 (reg 9+reg 8)) z 1 a :=
      setreg _ ((readreg (by decide) z9 (by omega)).add (readreg (by decide) z8 (by omega)))
    have a13 : a.mem 13=b := by simp [a,NatState.put,z13]
    have ed : BEval (cap σ) (incr 13) a 1 d :=
      setreg _ ((readreg (by decide) a13 (by omega)).add (lit (i:=1) (by omega)))
    have hd : Records pts l (b+1) d := (hz.put 9 _ (by decide) (by decide)).put _ _ (by decide) (by decide)
    have d9 : d.mem 9=(b+1)*2^l := by simp [d,a,NatState.put,Nat.succ_mul]
    have d21 : d.mem 21=s.mem 21 := by simp [d,a,NatState.put,z21]
    obtain ⟨n,t,et,nb,it,ot,t8,t12,t21,res⟩ := blocks_run hw hd width
      (by rw [d9,Nat.succ_mul b];omega) (by simp [d,a,NatState.put,z8]) d9
      (by simp [d,a,NatState.put,z12]) (by simp [d,NatState.put])
    refine ⟨_,_,.more tst (by change s.mem 9< s.mem 4;omega)
      (.seq eu (.seq ev (.seq ez (.seq ea (.seq ed (.skip _)))))) et,?_,
      it.trans f.inp,ot.trans f.out,t8,t12,t21.trans d21,res⟩
    rw [Nat.succ_mul b] at nb;omega
  · exact ⟨_,_,.stop tst (by change s.mem 4≤ s.mem 9;omega),by omega,rfl,rfl,h8,h12,rfl,h.finish (by omega)⟩
termination_by pts.length-b*2^l
decreasing_by rw [Nat.succ_mul b];omega
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree
open Expr (reg)
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
variable {pts : Points} {σ l : ℕ} {s : NatState}

def rise := Cmd.ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8), incr 12]) (.set 21 0)
def buildLoop := Cmd.whileLt 0 (reg 21) (cmds [.set 9 0,.set 13 0,blocks,rise])

theorem Records.layout (h : Records pts (l+1) 0 s) (large : pts.length≤2^l) :
    Layout s.mem pts (allLive pts) := by
  have high : height pts.length≤ l :=
    Nat.clog_le_of_le_pow (max_le (Nat.two_pow_pos l) large)
  exact ⟨h.sorted.1.1,h.sorted.1.2,fun r x get=>h.inv r x get (.inl (by omega)),
    fun a ha j hj=>h.done a j (.inl (by omega)) hj⟩

theorem build_loop {s : NatState} {l : ℕ} (hw : BoundedWords (pointWords pts) σ)
    (h : Records pts l 0 s) (hl : l≤ height pts.length) (width : 2^l≤2*(pts.length+1))
    (h8 : s.mem 8=2^l) (h12 : s.mem 12=l) (h21 : s.mem 21=1) :
    ∃ n t, BEval (cap σ) buildLoop s n t ∧ n≤180*(pts.length+1)*(H pts.length-l)+1 ∧
    t.input=s.input ∧ t.output=s.output ∧ Layout t.mem pts (allLive pts) := by
  have bg:=big σ;have sz:=sized hw
  let a := s.put 9 0
  let u := a.put 13 0
  have ea : BEval (cap σ) (.set 9 0) s 1 a := .set (by change 0< cap σ;omega)
  have eu : BEval (cap σ) (.set 13 0) a 1 u := .set (by change 0< cap σ;omega)
  have hu : Records pts l 0 u := (h.put 9 _ (by decide) (by decide)).put 13 _ (by decide) (by decide)
  have u21 : u.mem 21=1 := by simp [u,a,NatState.put,h21]
  obtain ⟨m,v,ev,mb,vi,vo,v8,v12,v21,hv⟩ := blocks_run hw hu width
    (by simp [u,a,NatState.put];omega) (by simp [u,a,NatState.put,h8]) (by simp [u,a,NatState.put])
    (by simp [u,a,NatState.put,h12]) (by simp [u,NatState.put])
  rw [u21] at v21
  simp only [Nat.zero_mul,Nat.sub_zero] at mb
  have v4 := hv.sorted.1.1
  have test : (reg 8).small (cap σ) v.mem ∧ (reg 4).small (cap σ) v.mem :=
    ⟨⟨.inl (by decide),by omega⟩,.inl (by decide),by omega⟩
  have guard : (0:Expr).small (cap σ) s.mem ∧ (reg 21).small (cap σ) s.mem :=
    ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩
  have start : (0:Expr).eval s.mem < (reg 21).eval s.mem := by change 0< s.mem 21;omega
  by_cases go : 2^l< pts.length
  · have small : l< height pts.length := by
      by_contra! le
      have := (Nat.le_pow_clog (by decide : 1<2) (max 1 pts.length)).trans
        (Nat.pow_le_pow_right (by decide : 0<2) le)
      omega
    let w := v.put 8 (2^(l+1))
    let z := w.put 12 (l+1)
    have ew : BEval (cap σ) (.set 8 (2*reg 8)) v 1 w := by
      unfold w;rw [pow_succ']
      exact setreg _ ((lit (i:=2) (by omega)).mul (readreg (by decide) v8 (by omega)))
    have w12 : w.mem 12=l := by simp [w,NatState.put,v12]
    have lr := Nat.lt_two_pow_self (n:=l)
    have ez : BEval (cap σ) (incr 12) w 1 z :=
      setreg _ ((readreg (by decide) w12 (by omega)).add (lit (i:=1) (by omega)))
    have step : BEval (cap σ) rise v 3 z :=
      .yes test (by change v.mem 8< v.mem 4;omega) (.seq ew (.seq ez (.skip _)))
    have hz : Records pts (l+1) 0 z := (hv.put 8 _ (by decide) (by decide)).put 12 _ (by decide) (by decide)
    obtain ⟨n,t,et,nb,ti,to',res⟩ := build_loop hw hz small (by rw [pow_succ'];omega)
      (by simp [z,w,NatState.put]) (by simp [z,NatState.put]) (by simp [z,w,NatState.put,v21])
    refine ⟨_,_,.more guard start (.seq ea (.seq eu (.seq ev (.seq step (.skip _))))) et,?_,
      ti.trans vi,to'.trans vo,res⟩
    have eq : H pts.length-l=(H pts.length-(l+1))+1 := by unfold H;omega
    rw [eq,Nat.mul_succ (180*(pts.length+1))]
    omega
  · let z := v.put 21 0
    have step : BEval (cap σ) rise v 2 z :=
      .no test (by change v.mem 4≤ v.mem 8;omega) (.set (by change 0< cap σ;omega))
    have z21 : z.mem 21=0 := by simp [z,NatState.put]
    have stop : BEval (cap σ) buildLoop z 1 z :=
      .stop ⟨by change 0< cap σ;omega,.inl (by decide),by omega⟩ (by change z.mem 21≤0;omega)
    have hz : Records pts (l+1) 0 z := hv.put 21 0 (by decide) (by decide)
    refine ⟨_,_,.more guard start (.seq ea (.seq eu (.seq ev (.seq step (.skip _))))) stop,
      ?_,vi,vo,hz.layout (by omega)⟩
    have := Nat.le_mul_of_pos_right (180*(pts.length+1)) (by unfold H;omega : 0< H pts.length-l)
    omega
termination_by H pts.length-l
decreasing_by unfold H;omega

theorem levels_build (hw : BoundedWords (pointWords pts) σ) (h : Sorted pts s) :
    ∃ n t, BEval (cap σ) buildLevels s n t ∧ n≤184*(pts.length+1)*H pts.length ∧
    t.input=s.input ∧ t.output=s.output ∧ Layout t.mem pts (allLive pts) := by
  have bg:=big σ
  let a := s.put 12 0
  let v := a.put 8 1
  let z := v.put 21 1
  have ea : BEval (cap σ) (.set 12 0) s 1 a := .set (by change 0< cap σ;omega)
  have ev : BEval (cap σ) (.set 8 1) a 1 v := .set (by change 1< cap σ;omega)
  have ez : BEval (cap σ) (.set 21 1) v 1 z := .set (by change 1< cap σ;omega)
  have init : Records pts 0 0 s := ⟨h,by intro r x hx cond;omega,by intro i j cond;omega⟩
  have hz : Records pts 0 0 z := ((init.put 12 _ (by decide) (by decide)).put 8 _ (by decide) (by decide)).put 21 _ (by decide) (by decide)
  obtain ⟨m,t,et,mb,ti,to',res⟩ := build_loop hw hz (by omega) (by simp;omega)
    (by simp [z,v,NatState.put]) (by simp [z,v,a,NatState.put]) (by simp [z,NatState.put])
  refine ⟨_,_,.seq ea (.seq ev (.seq ez (.seq et (.skip _)))),?_,ti,to',res⟩
  rw [Nat.sub_zero] at mb
  unfold H at *;nlinarith [Nat.zero_le (pts.length*height pts.length)]

theorem native_build (hw : BoundedWords (pointWords pts) σ) (tail : List ℕ) (inp : s.input=pointWords pts++tail) :
    ∃ n t, BEval (cap σ) buildCmd s n t ∧ n≤220*(pts.length+1)*H pts.length ∧
    t.input=tail ∧ t.output=s.output ∧ Layout t.mem pts (allLive pts) := by
  obtain ⟨u,eu,ui,uo,raw⟩ := read_arrays hw inp
  obtain ⟨m,v,ev,mb,vi,vo,sorted⟩ := sort_arrays hw raw
  obtain ⟨n,t,et,nb,ti,to',res⟩ := levels_build hw sorted
  refine ⟨_,_,.seq eu (.seq ev (.seq et (.skip _))),?_,ti.trans (vi.trans ui),to'.trans (vo.trans uo),res⟩
  unfold H at *;nlinarith [Nat.zero_le (pts.length*height pts.length)]
end DynApproxIdx.Main.RangeTree.RAM.Build

namespace DynApproxIdx.Main.RangeTree.RAM.Build
open DynApproxIdx.Main.RangeTree

open DynBrooks
open LiveCalls
set_option maxRecDepth 9000
set_option maxHeartbeats 7000000

theorem room : buildCmd.room := by
  simp only [buildCmd,inputArrays,inputPoint,sortX,mergeRuns,buildLevels,initializeCatalog,
    forUp,incr,cmds,setTable,Cmd.room,List.foldr]
  repeat' first | apply And.intro | decide | exact True.intro

theorem initial_space {w : ℕ} (c : Config w) (zero : ∀ a, 128≤ a → c.mem a=0) :
    usedCells c≤128 := by
  have sub : {a | c.mem a≠0} ⊆ (Finset.range 128 : Set ℕ) := by
    intro a ha
    apply Finset.mem_range.mpr
    by_contra! ge
    exact ha (zero _ ge)
  exact (Set.encard_le_encard sub).trans (by
    simp only [Set.encard_coe_eq_coe_finsetCard,Finset.card_range,Nat.cast_ofNat,le_refl])

theorem build_of_link (link : CommandLinkSpec) : LiveCalls.BuildSpec := by
  let M := buildCmd.emit.size+2
  refine ⟨8*(buildCmd.degree+1),M*220+128,by positivity,by positivity,?_⟩
  intro pts σ w pc P η c tail call entry code input zero
  let s : NatState := ⟨fun j => (c.mem j).toNat,c.input,c.output⟩
  obtain ⟨n,t,et,nb,ti,to',lay⟩ := native_build (s:=s) call.1 tail input
  have init : Matches s (view c) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨k,kb,exit',mt,inside,fr⟩ := link buildCmd room σ w call.2.2 s t n et P η pc c entry code init
  have bound : 128+k≤(M*220+128)*(pts.length+1)*H pts.length := by
    have e : k≤ M*220*(pts.length+1)*H pts.length :=
      kb.trans (by rw [Nat.mul_assoc M 220,Nat.mul_assoc M]; exact Nat.mul_le_mul_left M nb)
    have big : 128≤128*(pts.length+1)*H pts.length :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [Nat.add_mul,Nat.add_mul];omega
  refine ⟨k,by omega,⟨exit',inside,fun j hj=>(fr j hj).1⟩,mt.input.trans ti,mt.output.trans to',
    agree_represents mt lay,?_⟩
  intro j hj
  apply (fr j hj).2.trans
  have initSpace := initial_space c zero
  have total : 128+j≤(M*220+128)*(pts.length+1)*H pts.length := by omega
  have cast : ((128+j : ℕ) : ℕ∞)≤(((M*220+128)*(pts.length+1)*H pts.length : ℕ) : ℕ∞) := by
    exact_mod_cast total
  rw [Nat.cast_add,Nat.cast_ofNat] at cast
  exact (add_le_add_left initSpace _).trans cast
end DynApproxIdx.Main.RangeTree.RAM.Build

theorem solution :
    DynApproxIdx.Main.RangeTree.LiveCalls.BuildSpec :=
  DynApproxIdx.Main.RangeTree.RAM.Build.build_of_link DynApproxIdx.Main.native_command_link
