-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.erase_bounded_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:46:38.298154+00:00
-- url     : https://prove2.me/submissions/98260472-90c3-44ad-8469-da5a02dbeb69

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
@[simp] theorem addr_eq {f l b s g k a j : ℕ} :
    addr f l b s = addr g k a j ↔ f = g ∧ l = k ∧ b = a ∧ s = j := by simp [addr,Nat.pair_eq_pair]

theorem addr_ge (f l b s : ℕ) : 128 ≤ addr f l b s := by simp [addr]

theorem cap_gt_sigma (σ : ℕ) : σ < cap σ := by
  have pos : 0 < σ+3 := by omega
  have le : σ+3 ≤ (σ+3)^8 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 8)
  exact lt_of_lt_of_le (by omega : σ < σ+3) le

theorem words_point_le {pts : Points} {σ} (hw : BoundedWords (pointWords pts) σ) :
    pts.length ≤ σ ∧ ∀ p ∈ pts, p.1 ≤ σ ∧ p.2.1 ≤ σ ∧ p.2.2 ≤ σ := by
  refine ⟨hw _ (by simp [pointWords]),?_⟩
  intro p hp
  have inside (x : ℕ) (hx : x ∈ [p.1,p.2.1,p.2.2]) : x ≤ σ :=
    hw x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩))
  exact ⟨inside _ (by simp),inside _ (by simp),inside _ (by simp)⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_ge (σ : ℕ) : 128 < cap σ := by
  have := Nat.pow_le_pow_left (show 3 ≤ σ+3 by omega) 8
  norm_num at this
  exact lt_of_lt_of_le (by decide : 128 < 6561) this


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

theorem while_bounded {R : ℕ} {a b : Expr} {body : Cmd}
    (I : NatState → Prop) (potential : NatState → ℕ)
    (test : ∀ s, I s → a.small R s.mem ∧ b.small R s.mem)
    (exitCost : ∀ s, I s → 0 < potential s)
    (advance : ∀ s, I s → a.eval s.mem < b.eval s.mem →
      ∃ n t, BEval R body s n t ∧ I t ∧ 1+n+potential t ≤ potential s)
    (s : NatState) (inv : I s) :
    BRun R (.whileLt a b body) s (potential s) (fun t => I t ∧ b.eval t.mem ≤ a.eval t.mem) := by
  by_cases lt : a.eval s.mem < b.eval s.mem
  · obtain ⟨n,t,he,ht,hp⟩ := advance s inv lt
    obtain ⟨k,q,hq,hk,post⟩ := while_bounded I potential test exitCost advance t ht
    exact ⟨1+n+k,q,.more (test s inv) lt he hq,by omega,post⟩
  · exact ⟨1,s,.stop (test s inv) (by omega), exitCost s inv,inv,by omega⟩
termination_by potential s
decreasing_by omega

@[simp] theorem eval_address (m : ℕ → ℕ) (f l b s : Expr) :
    (address f l b s).eval m = addr (f.eval m) (l.eval m) (b.eval m) (s.eval m) := rfl
@[simp] theorem eval_table (m : ℕ → ℕ) (f l b s : Expr) :
    (table f l b s).eval m = m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) := rfl
@[simp] theorem addr_external (f l b s : ℕ) : Outside 64 (addr f l b s) := Or.inr (by simp [addr])
@[simp] theorem small_address (R : ℕ) (m) (f l b s : Expr) :
    (address f l b s).small R m ↔
      128 < R ∧ f.small R m ∧ l.small R m ∧ b.small R m ∧ s.small R m := Iff.rfl
@[simp] theorem small_table (R : ℕ) (m) (f l b s : Expr) :
    (table f l b s).small R m ↔
      (address f l b s).small R m ∧ m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) < R := by
  simp only [table, Expr.small, eval_address, addr_external, true_and]

@[simp] theorem natPut_here (s : NatState) (i x : ℕ) : (s.put i x).mem i = x := by simp [NatState.put]
theorem natPut_other (s : NatState) (j i x : ℕ) (h : i ≠ j) : (s.put j x).mem i = s.mem i := by
  simp [NatState.put,Function.update_of_ne h]

/-- Counted loops test before the first and after the last iteration.
The body preserves the counter and provides the invariant for its successor. -/
theorem forUp_bounded {R r N C} {lo hi : Expr} {body : Cmd}
    (I : ℕ → NatState → Prop) (s : NatState)
    (localReg : r < 64) (endSmall : N < R) (loSmall : lo.small R s.mem)
    (bounded : ∀ i st, I i st → i ≤ N ∧ st.mem r = i ∧ hi.eval st.mem = N ∧ hi.small R st.mem)
    (start : I (lo.eval s.mem) (s.put r (lo.eval s.mem)))
    (advance : ∀ i st, I i st → i < N → ∃ n u, BEval R body st n u ∧ n ≤ C ∧
      u.mem r = i ∧ I (i+1) (u.put r (i+1))) :
    BRun R (forUp r lo hi body) s (2+(N-lo.eval s.mem)*(C+2)) (I N) := by
  let J := fun st => I (st.mem r) st
  let potential := fun st : NatState => 1+(N-st.mem r)*(C+2)
  have stJ : J (s.put r (lo.eval s.mem)) := by simpa [J] using start
  have work := while_bounded (R := R) (a := Expr.reg r) (b := hi) (body := .seq body (incr r))
    J potential (fun st hj => by
      obtain ⟨hle,_,_,small⟩ := bounded _ _ hj
      exact ⟨⟨Or.inl localReg, hle.trans_lt endSmall⟩,small⟩)
    (fun st _ => by dsimp [potential]; omega) (fun st hj lt => by
      let i := st.mem r
      obtain ⟨_,_,eq,_⟩ := bounded _ _ hj
      have inside : i < N := by simpa [i,Expr.eval,eq] using lt
      obtain ⟨n,u,he,hn,hu,hnew⟩ := advance i st hj inside
      have inc : BEval R (incr r) u 1 (u.put r (i+1)) := by
        have hx : ((Expr.reg r)+1).small R u.mem := ⟨⟨Or.inl localReg,by omega⟩,by change 1<R; omega⟩
        simpa [incr, Expr.eval, Op.nat, hu] using (Executes.set (testOK := fun s a b => a.small R s.mem ∧ b.small R s.mem)
          (check := fun s e => e.small R s.mem) (readOK := fun x => x < R) (r := r) hx)
      refine ⟨n+1,_, .seq he inc, ?_, ?_⟩
      · simpa [J] using hnew
      · simp only [potential,natPut_here]
        change _ ≤ 1+(N-i)*(C+2)
        rw [show N-i = N-(i+1)+1 by omega,Nat.add_mul]
        omega) _ stJ
  obtain ⟨n,t,ht,hcost,j,done⟩ := work
  obtain ⟨le,_,eq,_⟩ := bounded _ _ j
  have endEq : t.mem r = N := by change _ ≤ t.mem r at done; omega
  refine ⟨1+n,t,.seq (.set loSmall) ht, ?_, endEq ▸ j⟩
  simp only [potential,natPut_here] at hcost
  omega

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_linear (σ : ℕ) : 8*(σ+1)+128 < cap σ := by
  have hp := Nat.pow_le_pow_right (n := σ+3) (by omega) (by decide : 5 ≤ 8)
  change _ < (σ+3)^8
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5)] : 8*(σ+1)+128 < (σ+3)^5) hp

theorem point_key_bound {pts : Points} {σ i} (hw : BoundedWords (pointWords pts) σ) (hi : i < pts.length) :
    (point pts i).1 ≤ σ ∧ (point pts i).2.1 ≤ σ := by
  have hh := (words_point_le hw).2 _ (List.getElem_mem hi)
  simpa [point,List.getElem?_eq_getElem hi] using And.intro hh.1 hh.2.1


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem evalSet {R r e s v} (h : e.small R s.mem) (eq : e.eval s.mem = v) :
    BEval R (.set r e) s 1 (s.put r v) := eq ▸ Executes.set h

theorem smallReg {R r} {s : NatState} (hr : r < 64) (v : s.mem r < R) :
    (reg r).small R s.mem := ⟨Or.inl hr,v⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

structure Changes (allow : ℕ → Prop) (s t : NatState) : Prop where
  input : t.input = s.input
  output : t.output = s.output
  keep : ∀ a, ¬ allow a → t.mem a = s.mem a

theorem Changes.refl {W} (s : NatState) : Changes W s s := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Changes.trans {W s t u} (a : Changes W s t) (b : Changes W t u) : Changes W s u :=
  ⟨b.input.trans a.input,b.output.trans a.output,fun i h => (b.keep i h).trans (a.keep i h)⟩
theorem Changes.put {W s t i v} (h : Changes W s t) (hi : W i) : Changes W s (t.put i v) :=
  ⟨h.input,h.output,fun a ha => (natPut_other _ _ _ _ (fun (eq : a = i) => ha (eq.symm ▸ hi))).trans (h.keep a ha)⟩
theorem Changes.mono {W V s t} (h : Changes W s t) (sub : ∀ a, W a → V a) : Changes V s t :=
  ⟨h.input,h.output,fun a ha => h.keep a (fun h => ha (sub a h))⟩

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)

@[simp] theorem catalog_length (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog]

theorem catalog_mem_lt {pts : Points} {l b i : ℕ} (hm : i ∈ catalog pts l b) : i < pts.length :=
  xOrder_ids.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_mergeSort.mp hm)))

theorem catalog_nodup (pts : Points) (l b : ℕ) : (catalog pts l b).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (xOrder_nodup pts).drop.take

theorem catalog_singleton {pts : Points} {b : ℕ} (h : b < pts.length) :
    catalog pts 0 b = [(xOrder pts)[b]'(by simpa using h)] := by
  have hb : b < (xOrder pts).length := by simpa using h
  unfold catalog; simp only [pow_zero,mul_one]; rw [List.drop_eq_getElem_cons hb]; change [_].mergeSort _ = _; simp

theorem full_nextLive {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) (j : ℕ) :
    nextLive ids S j = succID ids j := by
  classical
  by_cases inside : j+1 < ids.length
  · have hm := all _ (List.getElem_mem inside)
    simp only [nextLive,succID,List.drop_eq_getElem_cons inside,List.find?_cons, hm,decide_true,
      List.getElem?_eq_getElem inside]
  · have le : ids.length ≤ j+1 := by omega
    simp [nextLive,succID,List.drop_eq_nil_of_le le,List.getElem?_eq_none le]

theorem full_occupied {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) {k r : ℕ}
    (inside : r*2^k < ids.length) : occupied ids S k r = 1 := by
  classical
  have len : 0 < ((ids.drop (r*2^k)).take (2^k)).length := by
    simp only [List.length_take,List.length_drop]; have := Nat.two_pow_pos k; omega
  let piece := (ids.drop (r*2^k)).take (2^k)
  have mem := List.getElem_mem len
  exact if_pos ⟨piece[0],mem,all _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩

def AlwInit (l b a : ℕ) := 15 ≤ a ∧ a ≤ 19 ∨ ∃ f j, 4 ≤ f ∧ f ≤ 6 ∧ a = addr f l b j

theorem init_reg {l b r} (h : r < 15) : ¬ AlwInit l b r := by
  rintro (hr|⟨f,j,_,_,eq⟩)
  · omega
  · have := addr_ge f l b j; omega

theorem init_cell {l b f i} (h : f < 4) : ¬ AlwInit l b (addr f l b i) := by
  rintro (hr|⟨g,j,lo,_,eq⟩)
  · have := addr_ge f l b i; omega
  · have := (addr_eq.mp eq).1; omega

theorem init_allow_reg {l b r} (lo : 15 ≤ r) (hi : r ≤ 19) : AlwInit l b r := Or.inl ⟨lo,hi⟩
theorem init_allow_cell {l b f j} (lo : 4 ≤ f) (hi : f ≤ 6) : AlwInit l b (addr f l b j) :=
  Or.inr ⟨f,j,lo,hi,rfl⟩

/-- The identifiers have already been stored in y-order. -/
structure CatalogInput (R l b : ℕ) (ids : List ℕ) (s : NatState) : Prop where
  level : s.mem 12 = l
  block : s.mem 13 = b
  length : s.mem 14 = ids.length
  width : s.mem 8 = 2^l
  fits : ids.length ≤ 2^l
  bound : 2*2^l + l + b + 130 < R
  items : ∀ x ∈ ids, x+1 < R
  nodup : ids.Nodup
  slots : ∀ j (hj : j < ids.length), s.mem (addr 3 l b j) = ids[j]

theorem CatalogInput.frame {R l b ids s t} (h : CatalogInput R l b ids s)
    (w : Changes (AlwInit l b) s t) : CatalogInput R l b ids t := by
  refine ⟨(w.keep _ (init_reg (by decide))).trans h.level,(w.keep _ (init_reg (by decide))).trans h.block,
    (w.keep _ (init_reg (by decide))).trans h.length,(w.keep _ (init_reg (by decide))).trans h.width,
    h.fits,h.bound,h.items,h.nodup,?_⟩
  intro j hj; rw [w.keep _ (init_cell (by decide))]; exact h.slots j hj

def Threads (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ j (hj : j < ids.length), j < limit →
    s.mem (addr 4 l b ids[j]) = j ∧ s.mem (addr 5 l b j) = succID ids j

def Bits (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ k < limit, ∀ r, r*2^k < ids.length → s.mem (addr 6 l b (Nat.pair k r)) = 1

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

structure Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop where
  eval : e.eval s.mem = x
  small : e.small R s.mem

theorem Val.lit {R s x} (h : x < R) : Val R s (.lit x) x := ⟨rfl,h⟩
theorem Val.var {R s r x} (hr : r < 64) (hx : s.mem r = x) (h : x < R) : Val R s (reg r) x :=
  ⟨hx,Or.inl hr,hx ▸ h⟩
theorem Val.bin {R s e f x y} (a : Val R s e x) (op : Op) (b : Val R s f y) :
    Val R s (.bin op e f) (op.nat x y) :=
  ⟨congrArg₂ op.nat a.eval b.eval, a.small,b.small⟩
theorem Val.yes {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (lt : av < bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ lt) run
theorem Val.no {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (le : bv ≤ av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ le) run
theorem Val.assign {R s e x} (a : Val R s e x) (r : ℕ) : BEval R (.set r e) s 1 (s.put r x) :=
  evalSet a.small a.eval
theorem Val.store {R s a e ptr x} (ha : Val R s a ptr) (he : Val R s e x) (ext : Outside 64 ptr) :
    BEval R (.store a e) s 1 (s.put ptr x) := by
  rw [← ha.eval,← he.eval]; exact .store ha.small (ha.eval ▸ ext) he.small

theorem Val.addr {R s f l b j fv lv bv jv} (base : 128 < R) (hf : Val R s f fv)
    (hl : Val R s l lv) (hb : Val R s b bv) (hj : Val R s j jv) :
    Val R s (address f l b j) (DynApproxIdx.Main.RangeTree.addr fv lv bv jv) :=
  ⟨by rw [eval_address,hf.eval,hl.eval,hb.eval,hj.eval],base,hf.small,hl.small,hb.small,hj.small⟩

theorem Val.load {R s a ptr x} (h : Val R s a ptr) (ext : Outside 64 ptr)
    (hv : s.mem ptr = x) (hx : x < R) : Val R s (.load a) x := by
  refine ⟨by change s.mem (a.eval s.mem) = x; rw [h.eval,hv],h.small,h.eval ▸ ext,?_⟩
  rw [h.eval,hv]; exact hx

abbrev cf (f j : Expr) := table f (reg 12) (reg 13) j
abbrev cfWrite (f j v : Expr) := setTable f (reg 12) (reg 13) j v

theorem CatalogInput.addr {R s l b ids j i} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) :
    Val R s (address (.lit f) (reg 12) (reg 13) j) (addr f l b i) := by
  have bound := h.bound
  exact Val.addr (by omega) (.lit hf) (.var (by decide) h.level (by omega))
    (.var (by decide) h.block (by omega)) hj

theorem CatalogInput.slot {R s l b ids j i} (h : CatalogInput R l b ids s)
    (hj : Val R s j i) (hi : i < ids.length) : Val R s (cf 3 j) ids[i] := by
  have bound := h.bound; have item := h.items _ (List.getElem_mem hi)
  exact (h.addr 3 (by omega) hj).load (addr_external ..) (h.slots i hi) (by omega)

theorem CatalogInput.store {R s l b ids j i v x} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) (hv : Val R s v x) :
    BEval R (cfWrite (.lit f) j v) s 1 (s.put (DynApproxIdx.Main.RangeTree.addr f l b i) x) :=
  (h.addr f hf hj).store hv (addr_external ..)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def Cmd.avoids (a : ℕ) : Cmd → Prop
  | .read r | .set r _ => r ≠ a
  | .store e _ => ∀ m, e.eval m ≠ a
  | .seq x y | .ifLt _ _ x y => x.avoids a ∧ y.avoids a
  | .whileLt _ _ x => x.avoids a
  | .skip | .write _ => True

theorem BEval.keep {R c s n t a} (he : BEval R c s n t) (h : c.avoids a) :
    t.mem a = s.mem a := by
  induction he with
  | skip | write | stop => rfl
  | set | read => exact natPut_other _ _ _ _ (Ne.symm h)
  | store => exact natPut_other _ _ _ _ (Ne.symm (h _))
  | seq _ _ ih jh => exact (jh h.2).trans (ih h.1)
  | yes _ _ _ ih => exact ih h.1
  | no _ _ _ ih => exact ih h.2
  | more _ _ _ _ ih jh => exact (jh h).trans (ih h)

private theorem sortArray_avoids (e : Expr) (x : ℕ) (g : ℕ) (hg : 16 ≤ g) :
    ∀ m : ℕ → ℕ, (address (15-Expr.reg 7) 0 0 e).eval m ≠ addr g 0 0 x := by
  intro m h
  have eq := (addr_eq.mp h).1
  change 15-m 7 = g at eq; omega

theorem sort_high {R s n t} (he : BEval R sortX s n t) (g j : ℕ) (hg : 16 ≤ g) :
    t.mem (addr g 0 0 j) = s.mem (addr g 0 0 j) := by
  apply he.keep
  have ge := addr_ge g 0 0 j
  simp only [sortX,mergeRuns,forUp,cmds,List.foldr_cons,List.foldr_nil,incr,Cmd.avoids]
  repeat' constructor
  all_goals first | exact sortArray_avoids _ _ _ hg | omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def LiveAt (ids : List ℕ) (S : Set ℕ) (j : ℕ) := ∃ i, ids[j]?=some i ∧ i∈S

theorem LiveAt.lt {ids S j} (h : LiveAt ids S j) : j < ids.length := by
  obtain ⟨i,hi,_⟩ := h; exact (List.getElem?_eq_some_iff.mp hi).1

theorem live_at_get {ids S j i} (hj : ids[j]? = some i) : LiveAt ids S j ↔ i∈S := by
  constructor
  · rintro ⟨a,ha,mem⟩; rw [hj] at ha; cases ha; exact mem
  · exact fun h => ⟨i,hj,h⟩

def Piece (w b j : ℕ) := b*w ≤ j ∧ j < b*w+w

def HasLive (ids : List ℕ) (S : Set ℕ) (w b : ℕ) := ∃ j, LiveAt ids S j ∧ Piece w b j

theorem occupied_iff {ids S k b} :
    occupied ids S k b = if (Classical.propDecidable (HasLive ids S (2^k) b)).decide then 1 else 0 := by
  classical
  have iff : (∃ i ∈ (ids.drop (b*2^k)).take (2^k), i∈S) ↔ HasLive ids S (2^k) b := by
    constructor
    · rintro ⟨i,hi,live⟩
      obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp hi
      have lim : j < min (2^k) (ids.length-b*2^k) := by simpa using hj
      have opt : ids[b*2^k+j]? = some i := by
        rw [List.getElem?_eq_getElem (by omega : b*2^k+j < ids.length)]
        exact congrArg some (by simpa only [List.getElem_take,List.getElem_drop] using hv)
      exact ⟨b*2^k+j,⟨i,opt,live⟩,by simp [Piece];omega⟩
    · rintro ⟨j,⟨i,opt,live⟩,lo,hi⟩
      obtain ⟨len,val⟩ := List.getElem?_eq_some_iff.mp opt
      refine ⟨i,List.mem_iff_getElem.mpr ⟨j-b*2^k,by simp;omega,?_⟩,live⟩
      simpa only [List.getElem_take,List.getElem_drop, Nat.add_sub_of_le lo] using val
  unfold occupied
  by_cases h : HasLive ids S (2^k) b
  · simp [iff.mpr h,h]
  · rw [if_neg (fun ex => h (iff.mp ex))]; simp [h]

theorem occ_pos {ids S k b} : 0 < occupied ids S k b ↔ HasLive ids S (2^k) b := by
  classical
  rw [occupied_iff]; by_cases h : HasLive ids S (2^k) b <;> simp [h]

theorem occ_le_one (ids S k b) : occupied ids S k b ≤ 1 := by
  classical
  rw [occupied_iff]; split <;> decide

def DirLe (f : Bool) (x y : ℕ) := if f then x≤y else y≤x

structure Nearest (ids : List ℕ) (S : Set ℕ) (f : Bool) (fromSlot ans : ℕ) : Prop where
  bound : ans ≤ ids.length
  live : ans < ids.length → LiveAt ids S ans ∧ DirLe f fromSlot ans
  first : ∀ j, LiveAt ids S j → DirLe f fromSlot j → ans < ids.length ∧ DirLe f ans j

theorem nearest_exists (ids : List ℕ) (S : Set ℕ) (f : Bool) (start : ℕ) :
    ∃ ans, Nearest ids S f start ans := by
  classical
  let eligible := fun j => LiveAt ids S j ∧ DirLe f start j
  by_cases existsLive : ∃ j, eligible j
  · cases f with
    | true =>
      let ans := Nat.find existsLive
      have spec : eligible ans := Nat.find_spec existsLive
      exact ⟨ans,spec.1.lt.le,fun _ => spec,fun j hj elig => ⟨spec.1.lt,Nat.find_min' existsLive ⟨hj,elig⟩⟩⟩
    | false =>
      obtain ⟨j,mem⟩ := existsLive
      let reflected := fun r => r < ids.length ∧ eligible (ids.length-1-r)
      have ex : ∃ r, reflected r := by
        have lt := mem.1.lt
        exact ⟨ids.length-1-j,by omega,by simpa [show ids.length-1-(ids.length-1-j)=j by omega] using mem⟩
      let r := Nat.find ex
      let ans := ids.length-1-r
      have sp : reflected r := Nat.find_spec ex
      have aa : eligible ans := sp.2
      refine ⟨ans,aa.1.lt.le,fun _ => aa,fun k hk ek => ⟨aa.1.lt,?_⟩⟩
      have kk := hk.lt
      have rr : reflected (ids.length-1-k) := ⟨by omega,by simpa [show ids.length-1-(ids.length-1-k)=k by omega] using And.intro hk ek⟩
      have le : r ≤ ids.length-1-k := Nat.find_min' ex rr
      change k ≤ ids.length-1-r;omega
  · exact ⟨ids.length,le_rfl,fun h => (Nat.lt_irrefl _ h).elim,fun j hj he => (existsLive ⟨j,hj,he⟩).elim⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def sibAllowed (f : Bool) (b : ℕ) := if f then b%2=0 else b%2=1
def sib (f : Bool) (b : ℕ) := if f then b+1 else b-1
def favorite (f : Bool) (b : ℕ) := if f then 2*b else 2*b+1
def alternate (f : Bool) (b : ℕ) := if f then 2*b+1 else 2*b

/-- The scan has exhausted the eligible part of the current piece. -/
def Beyond (f : Bool) (w b a : ℕ) := if f then b*w+w≤a else a<b*w

structure Climbing (ids : List ℕ) (f : Bool) (start ans w b : ℕ) : Prop where
  start_piece : Piece w b start
  beyond : ans < ids.length → Beyond f w b ans

structure Located (ids : List ℕ) (f : Bool) (start ans w b : ℕ) : Prop where
  in_bounds : ans < ids.length
  answer_piece : Piece w b ans
  eligible : ∀ j, Piece w b j → DirLe f start j

private theorem pieces (w b j : ℕ) : Piece (2*w) b j ↔ Piece w (2*b) j ∨ Piece w (2*b+1) j := by
  simp only [Piece, Nat.add_mul,one_mul,show b*(2*w)=2*b*w by ring]; omega

private theorem halves (b : ℕ) : ∃ a, b=2*a ∨ b=2*a+1 := ⟨b/2,by omega⟩

private theorem sib_eligible {f w b start j} (hs : Piece w b start) (ok : sibAllowed f b)
    (hj : Piece w (sib f b) j) : DirLe f start j := by
  obtain ⟨a,rfl|rfl⟩ := halves b <;> cases f <;>
    simp [sibAllowed,sib,DirLe,Piece,Nat.add_mul] at * <;> omega

theorem locate_sibling {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans w b) (ok : sibAllowed f b) (yes : HasLive ids S w (sib f b)) :
    Located ids f start ans w (sib f b) := by
  obtain ⟨j,hj,inP⟩ := yes
  have eligible := sib_eligible cl.start_piece ok inP
  obtain ⟨inRange,best⟩ := goal.first j hj eligible
  have past := cl.beyond inRange
  refine ⟨inRange,?_,fun z hz => sib_eligible cl.start_piece ok hz⟩
  obtain ⟨a,rfl|rfl⟩ := halves b <;> cases f <;>
    simp [sibAllowed,sib,DirLe,Piece,Beyond,Nat.add_mul] at * <;> omega

theorem climb_parent {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans w b)
    (no : sibAllowed f b → ¬HasLive ids S w (sib f b)) :
    Climbing ids f start ans (2*w) (b/2) := by
  obtain ⟨a,rfl|rfl⟩ := halves b
  · have eq : 2*a/2=a := by omega
    rw [eq]; refine ⟨(pieces ..).mpr (Or.inl cl.start_piece),?_⟩
    intro live
    have past := cl.beyond live
    cases f with
    | false => simpa [Beyond,show a*(2*w)=2*a*w by ring] using past
    | true =>
      have absent := no (by simp [sibAllowed])
      have out : ¬Piece w (2*a+1) ans := fun h => absent ⟨ans,(goal.live live).1,h⟩
      simp only [Beyond,if_true,Piece,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *
      omega
  · have eq : (2*a+1)/2=a := by omega
    rw [eq]; refine ⟨(pieces ..).mpr (Or.inr cl.start_piece),?_⟩
    intro live
    have past := cl.beyond live
    cases f with
    | true =>
      simp only [Beyond,if_true,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *; omega
    | false =>
      have absent := no (by simp [sibAllowed])
      have sy : sib false (2*a+1) = 2*a := by simp [sib]
      have out : ¬Piece w (2*a) ans := fun h => absent ⟨ans,(goal.live live).1,sy ▸ h⟩
      simp only [Beyond,Bool.false_eq_true,if_false,Piece,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *
      omega

theorem located_child {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Located ids f start ans (2*w) b) :
    (HasLive ids S w (favorite f b) → Located ids f start ans w (favorite f b)) ∧
    (¬HasLive ids S w (favorite f b) → Located ids f start ans w (alternate f b)) := by
  have halves := (pieces ..).mp cl.answer_piece
  have scope (z) (h : Piece w (2*b) z ∨ Piece w (2*b+1) z) := cl.eligible z ((pieces ..).mpr h)
  cases f <;> constructor
  · rintro ⟨j,hj,pj⟩
    have best := (goal.first j hj (scope _ (Or.inr pj))).2
    refine ⟨cl.in_bounds,?_,fun _ h => scope _ (Or.inr h)⟩
    rcases halves with left|right
    · simp [Piece,DirLe,favorite,Nat.add_mul] at *; omega
    · exact right
  · intro no
    exact ⟨cl.in_bounds,halves.resolve_right (fun h => no ⟨ans,(goal.live cl.in_bounds).1,h⟩),fun _ h => scope _ (Or.inl h)⟩
  · rintro ⟨j,hj,pj⟩
    have best := (goal.first j hj (scope _ (Or.inl pj))).2
    refine ⟨cl.in_bounds,?_,fun _ h => scope _ (Or.inl h)⟩
    rcases halves with left|right
    · exact left
    · simp [Piece,DirLe,favorite,Nat.add_mul] at *; omega
  · intro no
    exact ⟨cl.in_bounds,halves.resolve_left (fun h => no ⟨ans,(goal.live cl.in_bounds).1,h⟩),fun _ h => scope _ (Or.inr h)⟩

theorem climbing_root {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (h : Climbing ids f start ans w b) (start_lt : start < ids.length) (width : ids.length ≤ w) :
    ans=ids.length := by
  have bound := goal.bound
  by_contra! diff; have lt : ans < ids.length := by omega
  have past := h.beyond lt; have ⟨lo,hi⟩ := h.start_piece
  have bz : b=0 := by
    by_contra! pos; have := Nat.le_mul_of_pos_left w (by omega : 0<b); omega
  subst b; cases f <;> simp [Beyond] at past <;> omega

theorem seek_leaf {ids S f start ans} (goal : Nearest ids S f start ans) :
    (LiveAt ids S start → Located ids f start ans 1 start) ∧
    (¬LiveAt ids S start → Climbing ids f start ans 1 start) := by
  constructor
  · intro live
    have refl : DirLe f start start := by cases f <;> simp [DirLe]
    obtain ⟨lt,best⟩ := goal.first start live refl
    have ok := (goal.live lt).2
    have eq : ans=start := by cases f <;> simp [DirLe] at * <;> omega
    refine ⟨lt,by simp [Piece,eq],?_⟩
    intro j pj; have je : j=start := by simp [Piece] at pj;omega
    exact je ▸ refl
  · intro no; refine ⟨by simp [Piece],?_⟩
    intro lt
    have ⟨live,ok⟩ := goal.live lt
    have diff : ans ≠ start := fun eq => no (eq ▸ live)
    cases f <;> simp [Beyond,DirLe] at * <;> omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev SeekReg (r : ℕ) := r=27 ∨ 35≤r ∧ r≤41
abbrev occExpr (k j : Expr) := cf 6 (.bin .pair k j)
abbrev hasSibExpr (f : Bool) : Expr := if f then 1-reg 36%2 else reg 36%2
abbrev sibExpr (f : Bool) : Expr := if f then reg 36+1 else reg 36-1
abbrev favExpr (f : Bool) : Expr := if f then 2*reg 36 else 2*reg 36+1
abbrev altExpr (f : Bool) : Expr := if f then 2*reg 36+1 else 2*reg 36

abbrev probeCmd (f : Bool) := cmds [.set 40 (sibExpr f),
  .ifLt (reg 40*reg 37) (reg 14)
    (.ifLt 0 (occExpr (reg 35) (reg 40)) (cmds [.set 36 (reg 40),.set 38 1]) .skip) .skip]

abbrev parentCmd := cmds [.set 36 (reg 36/2),incr 35,.set 37 (2*reg 37)]

abbrev advanceCmd (f : Bool) := cmds [.ifLt 0 (hasSibExpr f) (probeCmd f) .skip,
  .ifLt (reg 38) 1 parentCmd .skip]

abbrev upBody (f : Bool) := Cmd.ifLt 0 (reg 38) (.set 39 0)
  (.ifLt (reg 35) (reg 12) (advanceCmd f) (.set 39 0))

abbrev upCmd (f : Bool) := Cmd.whileLt 0 (reg 39) (upBody f)

abbrev childChoice := Cmd.ifLt (reg 40*reg 37) (reg 14)
  (.ifLt 0 (occExpr (reg 35) (reg 40)) (.set 36 (reg 40)) (.set 36 (reg 41))) (.set 36 (reg 41))

abbrev downBody (f : Bool) := cmds [.set 35 (reg 35-1),.set 37 (reg 37/2),.set 40 (favExpr f),
  .set 41 (altExpr f),childChoice]

abbrev downCmd (f : Bool) := Cmd.whileLt 0 (reg 35) (downBody f)

structure SeekInput (R l b : ℕ) (ids : List ℕ) (S : Set ℕ) (s : NatState) : Prop where
  level : s.mem 12 = l
  block : s.mem 13 = b
  length : s.mem 14 = ids.length
  fits : ids.length ≤ 2^l
  room : 4*2^l + l + b + 130 < R
  occupiedAt : ∀ k ≤ l, ∀ j, j*2^k < ids.length →
    s.mem (addr 6 l b (Nat.pair k j)) = occupied ids S k j

theorem seek_away {r : ℕ} (h : r<27 ∨ 27<r ∧ r<35 ∨ 41<r) : ¬SeekReg r := by
  rintro (eq|rng) <;> omega

theorem SeekInput.frame {R l b ids S s t} (h : SeekInput R l b ids S s) (fr : Changes SeekReg s t) :
    SeekInput R l b ids S t := by
  refine ⟨(fr.keep _ (by decide)).trans h.level,(fr.keep _ (by decide)).trans h.block,
    (fr.keep _ (by decide)).trans h.length,h.fits,h.room,?_⟩
  intro k hk j hj
  rw [fr.keep _ (seek_away (Or.inr (Or.inr (by have := addr_ge 6 l b (Nat.pair k j);omega))))]
  exact h.occupiedAt k hk j hj

theorem SeekInput.occ {R l b ids S s e f k j} (h : SeekInput R l b ids S s)
    (ve : Val R s e k) (vf : Val R s f j) (hk : k≤l) (inside : j*2^k < ids.length) :
    Val R s (occExpr e f) (occupied ids S k j) := by
  have room := h.room; have bound := occ_le_one ids S k j
  exact (Val.addr (by omega) (Val.lit (by omega : 6<R)) (.var (by decide) h.level (by omega))
    (.var (by decide) h.block (by omega)) (ve.bin .pair vf)).load (addr_external ..) (h.occupiedAt k hk j inside) (by omega)

theorem piece_left {j w b} (p : Piece w b j) : b*w ≤ j := p.1

theorem piece_node_lt {j w b N} (p : Piece w b j) (lt : j<N) (wpos : 0<w) : b<N :=
  (Nat.le_mul_of_pos_right _ wpos).trans_lt (p.1.trans_lt lt)

theorem sibVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (sibExpr f) (sib f b) := by
  cases f
  · exact v.bin .sub (Val.lit (by omega : 1<R))
  · exact v.bin .add (Val.lit (by omega : 1<R))

theorem hasSibVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (hasSibExpr f) (if f then 1-b%2 else b%2) := by
  cases f
  · exact v.bin .mod (Val.lit room)
  · exact (Val.lit (by omega : 1<R)).bin .sub (v.bin .mod (Val.lit room))

theorem hasSib_pos (f : Bool) (b : ℕ) :
    0 < (if f then 1-b%2 else b%2) ↔ sibAllowed f b := by cases f <;> simp [sibAllowed] <;> omega

theorem favVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (favExpr f) (favorite f b) := by
  cases f
  · exact ((Val.lit room).bin .mul v).bin .add (Val.lit (by omega : 1<R))
  · exact (Val.lit room).bin .mul v

theorem altVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (altExpr f) (alternate f b) := by
  cases f
  · exact (Val.lit room).bin .mul v
  · exact ((Val.lit room).bin .mul v).bin .add (Val.lit (by omega : 1<R))

theorem no_piece_beyond {ids S w b} (out : ids.length ≤ b*w) : ¬HasLive ids S w b := by
  rintro ⟨j,live,p⟩
  exact (Nat.not_lt_of_ge out) (p.1.trans_lt live.lt)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem child_search {R l b ids S s f start ans k p}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (whereAt : Located ids f start ans (2*2^k) p) (kl : k≤l)
    (vk : Val R s (reg 35) k) (vw : Val R s (reg 37) (2^k))
    (vf : Val R s (reg 40) (favorite f p)) (va : Val R s (reg 41) (alternate f p)) :
    ∃ n q, BEval R childChoice s n (s.put 36 q) ∧ n≤3 ∧ Located ids f start ans (2^k) q := by
  have room := env.room; have fit := env.fits
  have choice := located_child goal whereAt
  have vn : Val R s (reg 14) ids.length := .var (by decide) env.length (by omega)
  have zero : Val R s 0 0 := Val.lit (by omega : 0<R)
  by_cases inside : favorite f p * 2^k < ids.length
  · have vo := env.occ vk vf kl inside
    by_cases occ : 0 < occupied ids S k (favorite f p)
    · exact ⟨3,_,(vf.bin .mul vw).yes vn inside (zero.yes vo occ (vf.assign 36)),le_rfl,choice.1 (occ_pos.mp occ)⟩
    · exact ⟨3,_,(vf.bin .mul vw).yes vn inside (zero.no vo (Nat.le_of_not_gt occ) (va.assign 36)),le_rfl,
        choice.2 (fun active => occ (occ_pos.mpr active))⟩
  · exact ⟨2,_,(vf.bin .mul vw).no vn (Nat.le_of_not_gt inside) (va.assign 36),by decide,choice.2 (no_piece_beyond (Nat.le_of_not_gt inside))⟩

theorem down_run {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (whereAt : Located ids f start ans (2^k) p) (kl : k≤l)
    (level : s.mem 35=k) (node : s.mem 36=p) (width : s.mem 37=2^k) :
    BRun R (downCmd f) s (1+8*k) (fun t => Changes SeekReg s t ∧ t.mem 36=ans) := by
  have room := env.room; have fit := env.fits
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have two {t : NatState} : Val R t 2 2 := Val.lit (by omega : 2<R)
  have vk : Val R s (reg 35) k := .var (by decide) level (by omega)
  cases k with
  | zero =>
    have piece := whereAt.answer_piece
    have eq : p=ans := by simp [Piece] at piece;omega
    exact ⟨1,s,.stop ⟨zero.small,vk.small⟩ (by rw [vk.eval];exact Nat.le_refl 0),by decide,Changes.refl _,node.trans eq⟩
  | succ k =>
    have nlev : 2^(k+1) ≤ 2^l := Nat.pow_le_pow_right (by decide) kl
    have nw : 2^k ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
    have pw : Located ids f start ans (2*2^k) p := by simpa [pow_succ,Nat.mul_comm] using whereAt
    have pl := piece_node_lt whereAt.answer_piece whereAt.in_bounds (Nat.two_pow_pos _)
    have sf : favorite f p<R := by cases f <;> simp [favorite] <;> omega
    have sa : alternate f p<R := by cases f <;> simp [alternate] <;> omega
    let u := s.put 35 k
    let t := u.put 37 (2^k)
    let v := t.put 40 (favorite f p)
    let z := v.put 41 (alternate f p)
    have h₁ : BEval R (.set 35 (reg 35-1)) s 1 u := (vk.bin .sub one).assign _
    have vu : Val R u (reg 37) (2^(k+1)) := .var (by decide) (by simpa [u,NatState.put] using width) (by omega)
    have h₂ : BEval R (.set 37 (reg 37/2)) u 1 t := by
      have hh := (vu.bin .div two).assign 37
      change BEval R (.set 37 (reg 37/2)) u 1 (u.put 37 (2^(k+1)/2)) at hh
      simpa [pow_succ,t] using hh
    have vt : Val R t (reg 36) p := .var (by decide) (by simpa [t,u,NatState.put] using node) (by omega)
    have h₃ : BEval R (.set 40 (favExpr f)) t 1 v := (favVal f vt (by omega)).assign _
    have vv : Val R v (reg 36) p := .var (by decide) (by simpa [v,t,u,NatState.put] using node) (by omega)
    have h₄ : BEval R (.set 41 (altExpr f)) v 1 z := (altVal f vv (by omega)).assign _
    have fz : Changes SeekReg s z :=
      ((((Changes.refl _).put (by decide)).put (by decide)).put (by decide)).put (by decide)
    have z35 : z.mem 35=k := by simp [z,v,t,u,NatState.put]
    have z37 : z.mem 37=2^k := by simp [z,v,t,NatState.put]
    obtain ⟨m,q,hm,bm,pq⟩ := child_search (env.frame fz) goal pw (by omega) (.var (by decide) z35 (by omega))
      (.var (by decide) z37 (by omega)) (.var (by decide) (by simp [z,v,NatState.put]) sf) (.var (by decide) (natPut_here ..) sa)
    have fr : Changes SeekReg s (z.put 36 q) := fz.put (by decide)
    obtain ⟨n,last,hn,bn,fLast,eq⟩ := down_run (env.frame fr) goal pq (by omega)
      (by simpa [NatState.put] using z35) (natPut_here ..) (by simpa [NatState.put] using z37)
    have body : BEval R (downBody f) s (1+(1+(1+(1+(m+0))))) (z.put 36 q) :=
      .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq hm (.skip _)))))
    exact ⟨_,last,.more ⟨zero.small,vk.small⟩ (by rw [vk.eval];exact Nat.zero_lt_succ _) body hn,by omega,fr.trans fLast,eq⟩
termination_by k

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev ProbeReg (r : ℕ) := r=36 ∨ r=38 ∨ r=40
theorem probe_seek {r} (h : ProbeReg r) : SeekReg r := by rcases h with rfl|rfl|rfl <;> decide

def ProbeOutcome (ids : List ℕ) (S : Set ℕ) (f : Bool) (start ans k p : ℕ) (t : NatState) : Prop :=
  (t.mem 36=p ∧ t.mem 38=0 ∧ (sibAllowed f p → ¬HasLive ids S (2^k) (sib f p))) ∨
  (t.mem 36=sib f p ∧ t.mem 38=1 ∧ Located ids f start ans (2^k) (sib f p))

theorem try_sibling {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans (2^k) p) (inside : start < ids.length) (kl : k≤l)
    (sk : s.mem 35=k) (sp : s.mem 36=p) (sw : s.mem 37=2^k) (flag : s.mem 38=0) :
    BRun R (.ifLt 0 (hasSibExpr f) (probeCmd f) .skip) s 6
      (fun t => Changes ProbeReg s t ∧ ProbeOutcome ids S f start ans k p t) := by
  classical
  have room := env.room; have fit := env.fits
  have bound := Nat.pow_le_pow_right (by decide : 0<2) kl
  have pl := piece_node_lt cl.start_piece inside (Nat.two_pow_pos k)
  have vp : Val R s (reg 36) p := .var (by decide) sp (by omega)
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have has := hasSibVal f vp (by omega)
  by_cases ok : sibAllowed f p
  · have yes := (hasSib_pos f p).mpr ok
    let j := sib f p
    have js : j<R := by cases f <;> simp [j,sib] <;> omega
    let u := s.put 40 j
    have write : BEval R (.set 40 (sibExpr f)) s 1 u := (sibVal f vp (by omega)).assign _
    have fr : Changes ProbeReg s u := (Changes.refl _).put (by decide)
    have hu := env.frame (fr.mono (fun _ x => probe_seek x))
    have vj : Val R u (reg 40) j := .var (by decide) (natPut_here ..) js
    have vk : Val R u (reg 35) k := .var (by decide) (by simpa [u,NatState.put] using sk) (by omega)
    have vw : Val R u (reg 37) (2^k) := .var (by decide) (by simpa [u,NatState.put] using sw) (by omega)
    have vn : Val R u (reg 14) ids.length := .var (by decide) hu.length (by omega)
    have oldp : u.mem 36 = p := by simpa [u,NatState.put] using sp
    have oldf : u.mem 38 = 0 := by simpa [u,NatState.put] using flag
    by_cases valid : j*2^k < ids.length
    · have vo := hu.occ vk vj kl valid
      by_cases lit : 0 < occupied ids S k j
      · let v := u.put 36 j
        let t := v.put 38 1
        have select : BEval R (cmds [.set 36 (reg 40),.set 38 1]) u 2 t :=
          .seq (vj.assign 36) (.seq (one.assign 38) (.skip _))
        refine ⟨6,t,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).yes vn valid (zero.yes vo lit select)) (.skip _))),
          le_rfl,(fr.put (by decide)).put (by decide),Or.inr ⟨?_,natPut_here ..,locate_sibling goal cl ok (occ_pos.mp lit)⟩⟩
        simp [t,v,NatState.put,j]
      · exact ⟨4,u,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).yes vn valid
          (zero.no vo (Nat.le_of_not_gt lit) (.skip _))) (.skip _))),by decide,fr,
          Or.inl ⟨oldp,oldf,fun _ active => lit (occ_pos.mpr active)⟩⟩
    · exact ⟨3,u,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).no vn (Nat.le_of_not_gt valid) (.skip _)) (.skip _))),
        by decide,fr,Or.inl ⟨oldp,oldf,fun _ => no_piece_beyond (Nat.le_of_not_gt valid)⟩⟩
  · exact ⟨1,s,zero.no has (Nat.le_of_not_gt (fun h => ok ((hasSib_pos f p).mp h))) (.skip _),
      by decide,Changes.refl _,Or.inl ⟨sp,flag,fun h => (ok h).elim⟩⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def UpPost (ids : List ℕ) (f : Bool) (start ans l : ℕ) (s : NatState) : Prop :=
  (s.mem 38=0 ∧ ans=ids.length) ∨ (s.mem 38=1 ∧ ∃ k p, k≤l ∧ s.mem 35=k ∧ s.mem 36=p ∧
    s.mem 37=2^k ∧ Located ids f start ans (2^k) p)

theorem found_stop {R l ids f start ans k p s} (room : 2<R)
    (whereAt : Located ids f start ans (2^k) p) (kl : k≤l) (vk : s.mem 35=k)
    (vp : s.mem 36=p) (vw : s.mem 37=2^k) (found : s.mem 38=1) (go : s.mem 39=1) :
    BRun R (upCmd f) s 4 (fun t => Changes SeekReg s t ∧ UpPost ids f start ans l t) := by
  let t := s.put 39 0
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have vf : Val R s (reg 38) 1 := .var (by decide) found (by omega)
  have vg : Val R s (reg 39) 1 := .var (by decide) go (by omega)
  have last : Val R t (reg 39) 0 := .var (by decide) (natPut_here ..) (by omega)
  have stop : BEval R (upCmd f) t 1 t := .stop ⟨zero.small,last.small⟩ (last.eval ▸ Nat.le_refl 0)
  have body : BEval R (upBody f) s 2 t := zero.yes vf (by decide) (zero.assign _)
  exact ⟨4,t,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body stop,le_rfl,
    (Changes.refl _).put (by decide),Or.inr ⟨by simpa [t,NatState.put] using found,k,p,kl,
      by simpa [t,NatState.put] using vk,by simpa [t,NatState.put] using vp,by simpa [t,NatState.put] using vw,whereAt⟩⟩

theorem up_run {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans (2^k) p) (inside : start < ids.length) (kl : k≤l)
    (sk : s.mem 35=k) (sp : s.mem 36=p) (sw : s.mem 37=2^k) (flag : s.mem 38=0) (go : s.mem 39=1) :
    BRun R (upCmd f) s (6+16*(l-k)) (fun t => Changes SeekReg s t ∧ UpPost ids f start ans l t) := by
  have room := env.room; have fit := env.fits
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have one {u : NatState} : Val R u 1 1 := Val.lit (by omega : 1<R)
  have two {u : NatState} : Val R u 2 2 := Val.lit (by omega : 2<R)
  have vg : Val R s (reg 39) 1 := .var (by decide) go (by omega)
  have vf : Val R s (reg 38) 0 := .var (by decide) flag (by omega)
  have vk : Val R s (reg 35) k := .var (by decide) sk (by omega)
  have vl : Val R s (reg 12) l := .var (by decide) env.level (by omega)
  by_cases lt : k<l
  · obtain ⟨n,t,he,hn,ft,outcome⟩ := try_sibling env goal cl inside kl sk sp sw flag
    have tk := (ft.keep 35 (by decide)).trans sk; have tw := (ft.keep 37 (by decide)).trans sw
    have code := (ft.keep 39 (by decide)).trans go
    have fr := ft.mono (fun _ x => probe_seek x)
    rcases outcome with ⟨atP,no,none⟩|⟨atS,yes,found⟩
    · let u := t.put 36 (p/2)
      let v := u.put 35 (k+1)
      let z := v.put 37 (2^(k+1))
      have pl := piece_node_lt cl.start_piece inside (Nat.two_pow_pos k)
      have vp : Val R t (reg 36) p := .var (by decide) atP (by omega)
      have vv : Val R u (reg 35) k := .var (by decide) (by simpa [u,NatState.put] using tk) (by omega)
      have ww := Nat.pow_le_pow_right (by decide : 0<2) kl
      have vw : Val R v (reg 37) (2^k) := .var (by decide) (by simpa [v,u,NatState.put] using tw) (by omega)
      have w₁ : BEval R (.set 36 (reg 36/2)) t 1 u := (vp.bin .div two).assign _
      have w₂ : BEval R (incr 35) u 1 v := (vv.bin .add one).assign _
      have w₃ : BEval R (.set 37 (2*reg 37)) v 1 z := by
        have wr := (two.bin .mul vw).assign 37
        change BEval R (.set 37 (2*reg 37)) v 1 (v.put 37 (2*2^k)) at wr
        simpa [z,pow_succ,Nat.mul_comm] using wr
      have parent : BEval R parentCmd t 3 z := .seq w₁ (.seq w₂ (.seq w₃ (.skip _)))
      have tf : Val R t (reg 38) 0 := .var (by decide) no (by omega)
      have body : BEval R (upBody f) s (1+(1+(n+(4+0)))) z := zero.no vf (by decide) (vk.yes vl lt
        (.seq he (.seq (tf.yes one (by decide) parent) (.skip _))))
      have fz : Changes SeekReg s z := ((fr.put (by decide)).put (by decide)).put (by decide)
      have parentCl : Climbing ids f start ans (2^(k+1)) (p/2) := by
        simpa [pow_succ,Nat.mul_comm] using climb_parent goal cl none
      obtain ⟨m,last,run,bm,fl,post⟩ := up_run (env.frame fz) goal parentCl inside lt
        (by simp [z,v,NatState.put]) (by simp [z,v,u,NatState.put]) (natPut_here ..)
        (by simpa [z,v,u,NatState.put] using no) (by simpa [z,v,u,NatState.put] using code)
      exact ⟨_,last,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body run,by omega,fz.trans fl,post⟩
    · have tf : Val R t (reg 38) 1 := .var (by decide) yes (by omega)
      have body : BEval R (upBody f) s (1+(1+(n+(1+0)))) t := zero.no vf (by decide) (vk.yes vl lt
        (.seq he (.seq (tf.no one (by decide) (.skip _)) (.skip _))))
      obtain ⟨m,last,run,bm,fl,post⟩ := found_stop (by omega : 2<R) found kl tk atS tw yes code
      exact ⟨_,last,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body run,by omega,fr.trans fl,post⟩
  · have eq : k=l := by omega
    let t := s.put 39 0
    have last : Val R t (reg 39) 0 := .var (by decide) (natPut_here ..) (by omega)
    have stop : BEval R (upCmd f) t 1 t := .stop ⟨zero.small,last.small⟩ (last.eval ▸ Nat.le_refl 0)
    have body : BEval R (upBody f) s 3 t := zero.no vf (by decide) (vk.no vl (by omega) (zero.assign _))
    exact ⟨5,t,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body stop,by omega,
      (Changes.refl _).put (by decide),Or.inl ⟨by simpa [t,NatState.put] using flag,climbing_root goal cl inside (eq ▸ fit)⟩⟩
termination_by l-k
decreasing_by omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem up_preserves_result {R f s n t} (run : BEval R (upCmd f) s n t) : t.mem 27=s.mem 27 := by
  apply run.keep
  simp [upCmd,upBody,advanceCmd,parentCmd,probeCmd,cmds,incr,Cmd.avoids]

theorem live_leaf (ids S j) : HasLive ids S 1 j ↔ LiveAt ids S j := by
  constructor
  · rintro ⟨i,hi,loc⟩
    have eq : i=j := by simp [Piece] at loc;omega
    exact eq ▸ hi
  · exact fun h => ⟨j,h,by simp [Piece]⟩

private abbrev finishSeek (f : Bool) := Cmd.ifLt 0 (reg 38) (cmds [downCmd f,.set 27 (reg 36)]) .skip

private theorem finish_seek_run {R f l b ids S start ans s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans) (post : UpPost ids f start ans l s)
    (sentinel : s.mem 27 = ids.length) :
    BRun R (finishSeek f) s (3+8*l) (fun u => Changes SeekReg s u ∧ u.mem 27=ans) := by
  have room := env.room; have fit := env.fits; have bound := goal.bound
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  rcases post with ⟨none,empty⟩|⟨found,k,p,kl,vk,vp,vw,located⟩
  · have flag : Val R s (reg 38) 0 := .var (by decide) none (by omega)
    exact ⟨1,s,zero.no flag (by decide) (.skip _),by omega,Changes.refl _,sentinel.trans empty.symm⟩
  · obtain ⟨n,t,he,hn,ft,val⟩ := down_run env goal located kl vk vp vw
    have flag : Val R s (reg 38) 1 := .var (by decide) found (by omega)
    have result : Val R t (reg 36) ans := .var (by decide) val (by omega)
    exact ⟨_,_,zero.yes flag (by decide) (.seq he (.seq (result.assign _) (.skip _))),
      by omega,ft.put (by decide),natPut_here ..⟩

theorem seek_slot_run {R l b ids S f start ans s} (env : SeekInput R l b ids S s)
    (goal : Nearest ids S f start ans) (whereStart : s.mem 26=start)
    (startSmall : start<R) (domain : start < ids.length ∨ f=true) :
    BRun R (seekSlot f) s (40*(l+1)) (fun t => Changes SeekReg s t ∧ t.mem 27 = ans) := by
  have room := env.room; have fit := env.fits
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  let a := s.put 27 ids.length
  have fa : Changes SeekReg s a := (Changes.refl _).put (by decide)
  have ea := env.frame fa
  have vn : Val R s (reg 14) ids.length := .var (by decide) env.length (by omega)
  have vn' : Val R a (reg 14) ids.length := .var (by decide) ea.length (by omega)
  have va : Val R a (reg 26) start := .var (by decide) ((fa.keep _ (by decide)).trans whereStart) startSmall
  by_cases inside : start < ids.length
  · let u := a.put 35 0
    let v := u.put 36 start
    let t := v.put 37 1
    let flag := occupied ids S 0 start
    let z := t.put 38 flag
    let q := z.put 39 1
    have ft : Changes SeekReg s t := ((fa.put (by decide)).put (by decide)).put (by decide)
    have fq : Changes SeekReg s q := (ft.put (by decide)).put (by decide)
    have et := env.frame ft
    have startV : Val R u (reg 26) start := .var (by decide) (by simpa [u,a,NatState.put] using whereStart) startSmall
    have startT : Val R t (reg 26) start := .var (by decide) ((ft.keep _ (by decide)).trans whereStart) startSmall
    have load : Val R t (occExpr 0 (reg 26)) flag := et.occ zero startT (Nat.zero_le _) (by simpa using inside)
    have q35 : q.mem 35=0 := by simp [q,z,t,v,u,NatState.put]
    have q36 : q.mem 36=start := by simp [q,z,t,v,NatState.put]
    have q37 : q.mem 37=2^0 := by simp [q,z,t,NatState.put]
    have q38 : q.mem 38=flag := by simp [q,z,NatState.put]
    have q27 : q.mem 27=ids.length := by simp [q,z,t,v,u,a,NatState.put]
    have upward : BRun R (upCmd f) q (6+16*l) (fun t => Changes SeekReg q t ∧ UpPost ids f start ans l t) := by
      by_cases lit : LiveAt ids S start
      · have positive : 0<flag := occ_pos.mpr (by simpa only [pow_zero] using (live_leaf ..).mpr lit)
        have oneFlag : flag=1 := by have := occ_le_one ids S 0 start; change flag ≤ 1 at this;omega
        obtain ⟨n,t,he,hn,post⟩ := found_stop (by omega : 2<R) ((seek_leaf goal).1 lit) (Nat.zero_le l) q35 q36 q37
          (q38.trans oneFlag) (natPut_here ..)
        exact ⟨n,t,he,by omega,post⟩
      · have neg : ¬HasLive ids S (2^0) start := by simpa [live_leaf] using lit
        have zeroFlag : flag=0 := Nat.eq_zero_of_not_pos (fun hh => neg (occ_pos.mp hh))
        simpa using up_run (env.frame fq) goal ((seek_leaf goal).2 lit) inside (Nat.zero_le l)
          q35 q36 q37 (q38.trans zeroFlag) (natPut_here ..)
    obtain ⟨n,y,hy,hn,fy,post⟩ := upward
    obtain ⟨m,last,hm,bm,fl,ansEq⟩ := finish_seek_run (env.frame (fq.trans fy)) goal post
      ((up_preserves_result hy).trans q27)
    refine ⟨_,last,.seq (vn.assign _) (.seq (va.yes vn' inside (.seq (zero.assign _)
      (.seq (startV.assign _) (.seq (one.assign _) (.seq (load.assign _) (.seq (one.assign _)
        (.seq hy (.seq hm (.skip _))))))))) (.skip _)),by omega,(fq.trans fy).trans fl,ansEq⟩
  · have dir := domain.resolve_left inside
    have answer : ans=ids.length := by
      by_contra! diff; have lt : ans < ids.length := lt_of_le_of_ne goal.bound diff
      have ⟨_,elig⟩ := goal.live lt; simp [dir,DirLe] at elig;omega
    exact ⟨2,a,.seq (vn.assign _) (.seq (va.no vn' (Nat.le_of_not_gt inside) (.skip _)) (.skip _)),
      by omega,fa,(natPut_here ..).trans answer.symm⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def encodedSlot (ids : List ℕ) (j : ℕ) := (ids[j]?.map Nat.succ).getD 0

theorem encoded_empty {ids : List ℕ} : encodedSlot ids ids.length = 0 := by simp [encodedSlot]
theorem encoded_some {ids : List ℕ} {j i : ℕ} (h : ids[j]?=some i) : encodedSlot ids j=i+1 := by simp [encodedSlot,h]

theorem next_nearest {ids S j z} (n : Nearest ids S true (j+1) z) :
    nextLive ids S j = encodedSlot ids z := by
  classical
  by_cases inside : z < ids.length
  · have ⟨⟨x,hx,mem⟩,le⟩ := n.live inside
    change j+1≤z at le
    have find : (ids.drop (j+1)).find? (fun i => decide (i∈S)) = some x := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨by simpa using mem,z-(j+1),by simp;omega,?_,?_⟩
      · simp only [List.getElem_drop,Nat.add_sub_of_le le]; exact (List.getElem?_eq_some_iff.mp hx).2
      · intro a ha
        simp only [List.getElem_drop,Bool.not_eq_true',decide_eq_false_iff_not]
        intro live
        have hidx : j+1+a < ids.length := by omega
        have hlive : LiveAt ids S (j+1+a) := ⟨_,List.getElem?_eq_getElem hidx,live⟩
        have min := (n.first _ hlive (by change j+1≤j+1+a;omega)).2
        change z≤j+1+a at min;omega
    simp [nextLive,encodedSlot,hx,find]
  · have eq : z=ids.length := le_antisymm n.bound (by omega)
    rw [eq,encoded_empty]
    have find : (ids.drop (j+1)).find? (fun i => decide (i∈S)) = none := by
      apply List.find?_eq_none.mpr
      intro i hm h
      obtain ⟨a,ha,val⟩ := List.mem_iff_getElem.mp hm
      have lim : j+1+a < ids.length := by simp at ha;omega
      have lookup : ids[j+1+a]?=some i := by
        rw [List.getElem?_eq_getElem lim]; exact congrArg some (by simpa only [List.getElem_drop] using val)
      exact inside (n.first _ ⟨i,lookup,by simpa using h⟩ (by change j+1≤j+1+a;omega)).1
    simp [nextLive,find]

theorem next_small {ids : List ℕ} {S : Set ℕ} {R : ℕ}
    (h : ∀ i ∈ ids, i+1<R) (pos : 0<R) (j : ℕ) : nextLive ids S j<R := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (j+1)
  rw [next_nearest hz]
  cases hx : ids[z]? with
  | none => simpa [encodedSlot,hx] using pos
  | some i => rw [encoded_some hx]; exact h i (List.mem_of_getElem? hx)

theorem erased_slot {ids : List ℕ} {S : Set ℕ} {deleted t j : ℕ} (nd : ids.Nodup) (hx : ids[t]?=some deleted) :
    LiveAt ids (S \ {deleted}) j ↔ LiveAt ids S j ∧ j≠t := by
  constructor
  · rintro ⟨i,hi,mem⟩
    refine ⟨⟨i,hi,mem.1⟩,?_⟩
    rintro rfl; rw [hi] at hx; cases hx; exact mem.2 rfl
  · rintro ⟨⟨i,hi,live⟩,ne⟩
    refine ⟨i,hi,live,?_⟩
    intro eq; change i=deleted at eq
    obtain ⟨hit,val⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨htt,delval⟩ := List.getElem?_eq_some_iff.mp hx
    exact ne (nd.getElem_inj_iff.mp (val.trans (eq.trans delval.symm)))

theorem next_skip_erased {ids S t j x} (nd : ids.Nodup) (hx : ids[t]?=some x)
    (miss : ¬Nearest ids S true (j+1) t) :
    nextLive ids (S \ {x}) j = nextLive ids S j := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (j+1)
  have diff : z≠t := fun eq => miss (eq ▸ hz)
  have updated : Nearest ids (S \ {x}) true (j+1) z := by
    refine ⟨hz.bound,fun inside => ?_,fun k hk el => hz.first k ((erased_slot nd hx).mp hk).1 el⟩
    obtain ⟨live,el⟩ := hz.live inside
    exact ⟨(erased_slot nd hx).mpr ⟨live,diff⟩,el⟩
  rw [next_nearest updated,next_nearest hz]

theorem next_replace_erased {ids S t p x} (nd : ids.Nodup) (hx : ids[t]?=some x)
    (lt : p<t) (gap : ∀ k, p<k → k<t → ¬ LiveAt ids S k) :
    nextLive ids (S \ {x}) p = nextLive ids S t := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (t+1)
  have updated : Nearest ids (S \ {x}) true (p+1) z := by
    refine ⟨hz.bound,fun inside => ?_,?_⟩
    · obtain ⟨live,el⟩ := hz.live inside
      change t+1≤z at el
      exact ⟨(erased_slot nd hx).mpr ⟨live,by omega⟩,by change p+1≤z;omega⟩
    · intro k hk el; obtain ⟨live,diff⟩ := (erased_slot nd hx).mp hk
      apply hz.first k live
      change p+1≤k at el; change t+1≤k
      by_contra! h; exact gap k (by omega) (by omega) live
  rw [next_nearest updated,next_nearest hz]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def sibling (j : ℕ) := if j%2=0 then j+1 else j-1

theorem sibling_ne (j : ℕ) : sibling j ≠ j := by unfold sibling; split <;> omega

theorem piece_div {w b j : ℕ} (pos : 0<w) : Piece w b j ↔ j/w=b := by
  constructor
  · intro ⟨lo,hi⟩
    have le := (Nat.le_div_iff_mul_le pos).mpr lo
    have upper := (Nat.div_lt_iff_lt_mul pos).mpr (show j < (b+1)*w by simpa [Nat.add_mul] using hi)
    omega
  · intro eq
    refine ⟨(Nat.le_div_iff_mul_le pos).mp eq.ge,?_⟩
    simpa [Nat.add_mul] using (Nat.div_lt_iff_lt_mul pos).mp (by omega : j/w<b+1)

theorem occ_eq_of_iff {ids S T k b c} (iff : HasLive ids S (2^k) b ↔ HasLive ids T (2^k) c) :
    occupied ids S k b = occupied ids T k c := by
  have b1 := occ_le_one ids S k b; have b2 := occ_le_one ids T k c
  have eq := (occ_pos (ids := ids) (S := S) (k := k) (b := b)).trans (iff.trans occ_pos.symm)
  omega

theorem occ_off_path {ids S x t k b} (nd : ids.Nodup) (del : ids[t]?=some x) (away : t/2^k ≠ b) :
    occupied ids (S \ {x}) k b = occupied ids S k b := by
  apply occ_eq_of_iff
  constructor
  · rintro ⟨i,hi,p⟩; exact ⟨i,((erased_slot nd del).mp hi).1,p⟩
  · rintro ⟨i,hi,p⟩
    exact ⟨i,(erased_slot nd del).mpr ⟨hi,fun eq => away ((piece_div (Nat.two_pow_pos k)).mp (eq ▸ p))⟩,p⟩

theorem erased_leaf {ids S x t} (nd : ids.Nodup) (del : ids[t]?=some x) : occupied ids (S \ {x}) 0 t=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have live := (live_leaf ..).mp (by simpa only [pow_zero] using occ_pos.mp pos)
  exact ((erased_slot nd del).mp live).2 rfl

theorem hasLive_parent {ids S w j} (pos : 0<w) :
    HasLive ids S (w*2) (j/2) ↔ HasLive ids S w j ∨ HasLive ids S w (sibling j) := by
  have partition (t : ℕ) : Piece (w*2) (j/2) t ↔ Piece w j t ∨ Piece w (sibling j) t := by
    rw [piece_div (by omega),piece_div pos,piece_div pos,← Nat.div_div_eq_div_mul]
    unfold sibling;split <;> omega
  constructor
  · rintro ⟨i,hi,p⟩
    exact ((partition i).mp p).elim (fun h => Or.inl ⟨i,hi,h⟩) (fun h => Or.inr ⟨i,hi,h⟩)
  · rintro (⟨i,hi,p⟩|⟨i,hi,p⟩)
    exact ⟨i,hi,(partition i).mpr (Or.inl p)⟩
    exact ⟨i,hi,(partition i).mpr (Or.inr p)⟩

theorem occ_parent (ids S k j) :
    occupied ids S (k+1) (j/2) = max (occupied ids S k j) (occupied ids S k (sibling j)) := by
  have a := occ_le_one ids S (k+1) (j/2); have b := occ_le_one ids S k j; have c := occ_le_one ids S k (sibling j)
  have heq : 0<occupied ids S (k+1) (j/2) ↔ 0<occupied ids S k j ∨ 0<occupied ids S k (sibling j) := by
    rw [occ_pos,occ_pos,occ_pos,pow_succ]; exact hasLive_parent (Nat.two_pow_pos _)
  omega

theorem occ_out {ids S k b} (h : ids.length ≤ b*2^k) : occupied ids S k b = 0 :=
  Nat.eq_zero_of_not_pos (fun p => no_piece_beyond h (occ_pos.mp p))

theorem ancestor_index (t k : ℕ) : t/2^(k+1)=(t/2^k)/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]

noncomputable abbrev PathBit (ids : List ℕ) (S : Set ℕ) (x t k : ℕ) := occupied ids (S \ {x}) k (t/2^k)

theorem path_succ {ids S x t} (nd : ids.Nodup) (del : ids[t]?=some x) (k : ℕ) :
    PathBit ids S x t (k+1) = max (PathBit ids S x t k) (occupied ids S k (sibling (t/2^k))) := by
  unfold PathBit; rw [ancestor_index,occ_parent,occ_off_path nd del (Ne.symm (sibling_ne _))]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def NodeThreads (m : ℕ → ℕ) (ids : List ℕ) (S : Set ℕ) (l b : ℕ) : Prop :=
  ∀ j, LiveAt ids S j → m (addr 5 l b j) = nextLive ids S j

abbrev threadRepair := Cmd.ifLt 0 (reg 25) (cmds [
  .set 26 (reg 25-1),seekSlot false,
  .ifLt (reg 27) (reg 14) (cfWrite 5 (reg 27) (cf 5 (reg 25))) .skip]) .skip

def ThreadChange (l b a : ℕ) := a=26 ∨ SeekReg a ∨ ∃ j, a=addr 5 l b j
theorem thread_old {l b f k c j} (h : f≠5 ∨ k≠l ∨ c≠b) : ¬ThreadChange l b (addr f k c j) := by
  rintro (eq|reg|⟨a,eq⟩)
  · have := addr_ge f k c j;omega
  · exact seek_away (Or.inr (Or.inr (by have := addr_ge f k c j;omega))) reg
  · obtain ⟨eq₁,eq₂,eq₃,_⟩ := addr_eq.mp eq; omega

theorem thread_reg {l b r} (h : r<26) : ¬ThreadChange l b r := by
  rintro (eq|reg|⟨j,eq⟩)
  · omega
  · exact seek_away (Or.inl (by omega)) reg
  · have := addr_ge 5 l b j;omega

private theorem next_unchanged {ids S t x p j} (nd : ids.Nodup) (del : ids[t]?=some x) (tpos : 0<t)
    (pred : Nearest ids S false (t-1) p) (live : LiveAt ids (S \ {x}) j) (ne : j≠p) :
    nextLive ids (S \ {x}) j = nextLive ids S j := by
  apply next_skip_erased nd del
  intro target
  have valid := (List.getElem?_eq_some_iff.mp del).1
  have ⟨jl,_⟩ := (erased_slot nd del).mp live
  have before := (target.live valid).2
  change j+1≤t at before
  have ⟨pl,cmp⟩ := pred.first _ jl (by change j≤t-1;omega)
  change j≤p at cmp
  have ⟨lp,limit⟩ := pred.live pl
  change p ≤ t-1 at limit
  have wrong := (target.first _ lp (by change j+1≤p;omega)).2
  change t≤p at wrong;omega

private theorem copy_successor {ids S t x p} (nd : ids.Nodup) (del : ids[t]?=some x) (tpos : 0<t)
    (pred : Nearest ids S false (t-1) p) (pl : p < ids.length) :
    nextLive ids (S \ {x}) p = nextLive ids S t := by
  have before := (pred.live pl).2
  change p≤t-1 at before
  apply next_replace_erased nd del (by omega)
  intro k lo hi active
  have wrong := (pred.first k active (by change k≤t-1;omega)).2
  change k≤p at wrong;omega

theorem repair_thread_run {R l b ids S s x t} (env : SeekInput R l b ids S s)
    (threads : NodeThreads s.mem ids S l b) (nd : ids.Nodup) (del : ids[t]?=some x)
    (live : x∈S) (items : ∀ i ∈ ids, i+1<R) (slot : s.mem 25=t) :
    BRun R threadRepair s (45*(l+1)) (fun v =>
      Changes (ThreadChange l b) s v ∧ NodeThreads v.mem ids (S \ {x}) l b) := by
  have valid := (List.getElem?_eq_some_iff.mp del).1
  have room := env.room;have fit := env.fits
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have one {u : NatState} : Val R u 1 1 := Val.lit (by omega : 1<R)
  have vt : Val R s (reg 25) t := .var (by decide) slot (by omega)
  by_cases pos : 0<t
  · obtain ⟨p,pred⟩ := nearest_exists ids S false (t-1)
    let u := s.put 26 (t-1)
    have eu : SeekInput R l b ids S u := by
      refine ⟨by simpa [u,NatState.put] using env.level,by simpa [u,NatState.put] using env.block,
        by simpa [u,NatState.put] using env.length,fit,room,?_⟩
      intro k hk j hj
      exact (natPut_other _ _ _ _ (by have := addr_ge 6 l b (Nat.pair k j);omega)).trans (env.occupiedAt k hk j hj)
    have wr : BEval R (.set 26 (reg 25-1)) s 1 u := (vt.bin .sub one).assign _
    obtain ⟨n,v,he,hn,fv,vp⟩ := seek_slot_run eu pred (natPut_here ..) (by omega) (Or.inl (by omega))
    have ev := eu.frame fv
    have fu : Changes (ThreadChange l b) s u := (Changes.refl _).put (Or.inl rfl)
    have fAll := fu.trans (fv.mono fun _ h => Or.inr (Or.inl h))
    have smallP := pred.bound.trans_lt (fit.trans_lt (by omega : 2^l<R))
    have pv : Val R v (reg 27) p := .var (by decide) vp smallP
    have len : Val R v (reg 14) ids.length := .var (by decide) ev.length (by omega)
    have old (j : ℕ) : v.mem (addr 5 l b j)=s.mem (addr 5 l b j) := by
      have g := addr_ge 5 l b j
      exact (fv.keep _ (seek_away (Or.inr (Or.inr (by omega))))).trans (natPut_other _ _ _ _ (by omega))
    by_cases inside : p < ids.length
    · have value : Val R v (reg 25) t := .var (by decide) ((fAll.keep 25 (thread_reg (by decide))).trans slot) (by omega)
      have lv : Val R v (reg 12) l := .var (by decide) ev.level (by omega)
      have bv : Val R v (reg 13) b := .var (by decide) ev.block (by omega)
      have field : Val R v 5 5 := Val.lit (by omega : 5<R)
      have addrT := Val.addr (by omega : 128<R) field lv bv value
      have next := addrT.load (addr_external ..) ((old t).trans (threads t ⟨x,del,live⟩)) (next_small items (by omega) t)
      have addrP := Val.addr (by omega : 128<R) field lv bv pv
      let z := v.put (addr 5 l b p) (nextLive ids S t)
      have store : BEval R (cfWrite 5 (reg 27) (cf 5 (reg 25))) v 1 z := addrP.store next (addr_external ..)
      refine ⟨_,z,zero.yes vt pos (.seq wr (.seq he (.seq (pv.yes len inside store) (.skip _)))),
        by omega,fAll.put (Or.inr (Or.inr ⟨p,rfl⟩)),?_⟩
      intro j hj
      by_cases eq : j=p
      · subst j; exact (natPut_here ..).trans (copy_successor nd del pos pred inside).symm
      · have before := ((erased_slot nd del).mp hj).1
        rw [show z.mem (addr 5 l b j)=v.mem (addr 5 l b j) from natPut_other _ _ _ _ (by simp [addr_eq,eq]),
          old,threads _ before,next_unchanged nd del pos pred hj eq]
    · refine ⟨_,v,zero.yes vt pos (.seq wr (.seq he (.seq (pv.no len (Nat.le_of_not_gt inside) (.skip _)) (.skip _)))),
        by omega,fAll,?_⟩
      intro j hj
      have oldLive := ((erased_slot nd del).mp hj).1
      have ne : j≠p := by have := hj.lt; omega
      rw [old,threads _ oldLive,next_unchanged nd del pos pred hj ne]
  · refine ⟨1,s,zero.no vt (Nat.le_of_not_gt pos) (.skip _),by omega,Changes.refl _,?_⟩
    intro j hj
    have eq := next_skip_erased (S := S) (j := j) nd del (fun h => by
      have e := (h.live valid).2;change j+1≤t at e;omega)
    exact (threads _ ((erased_slot nd del).mp hj).1).trans eq.symm

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev setSibling := Cmd.ifLt (reg 36%2) 1 (.set 40 (reg 36+1)) (.set 40 (reg 36-1))
abbrev copySibling := Cmd.ifLt (reg 40*reg 37) (reg 14) (.set 38 (occExpr (reg 35) (reg 40))) .skip
abbrev updateFlag := Cmd.ifLt (reg 35) (reg 12)
  (.ifLt (reg 38) 1 (cmds [setSibling,copySibling]) .skip) .skip
abbrev bitBody := cmds [cfWrite 6 (.bin .pair (reg 35) (reg 36)) (reg 38),updateFlag,
  incr 35,.set 36 (reg 36/2),.set 37 (2*reg 37)]
abbrev bitLoop := Cmd.whileLt (reg 35) (reg 12+1) bitBody
abbrev FlagReg (a : ℕ) := a=38 ∨ a=40
abbrev BitReg (a : ℕ) := 35≤a ∧ a≤40
def BitWrite (l b a : ℕ) := BitReg a ∨ ∃ i, a=addr 6 l b i

def PartialBits (m : ℕ → ℕ) (l b : ℕ) (ids : List ℕ) (S : Set ℕ) (x done : ℕ) : Prop :=
  ∀ k ≤ l, ∀ j, j*2^k < ids.length → m (addr 6 l b (Nat.pair k j)) =
    if k < done then occupied ids (S \ {x}) k j else occupied ids S k j

theorem bit_reg {l b r} (h : r<35) : ¬ BitWrite l b r := by
  rintro (rng|⟨j,eq⟩)
  · unfold BitReg at rng;omega
  · have := addr_ge 6 l b j;omega

theorem partial_regs {s t l b ids S x done} (p : PartialBits s.mem l b ids S x done)
    (fr : Changes BitReg s t) : PartialBits t.mem l b ids S x done := by
  intro k hk r hr
  rw [fr.keep _ (by have := addr_ge 6 l b (Nat.pair k r); unfold BitReg;omega)]
  exact p k hk r hr

theorem partial_write {s : NatState} {l b x t k : ℕ} {ids : List ℕ} {S : Set ℕ} (nd : ids.Nodup) (del : ids[t]?=some x) (h : PartialBits s.mem l b ids S x k) :
    PartialBits (s.put (addr 6 l b (Nat.pair k (t/2^k))) (PathBit ids S x t k)).mem l b ids S x (k+1) := by
  intro i hi r good
  by_cases same : i=k
  · subst i; simp only [Nat.lt_succ_self,if_true]
    by_cases atPath : r=t/2^k
    · subst r; exact natPut_here ..
    · rw [natPut_other _ _ _ _ (by simp [addr_eq,Nat.pair_eq_pair,atPath]),h k hi r good,
        if_neg (Nat.lt_irrefl _),occ_off_path nd del (Ne.symm atPath)]
  · rw [natPut_other _ _ _ _ (by simp [addr_eq,Nat.pair_eq_pair,same]),h i hi r good]
    by_cases lt : i<k <;> simp [lt, show (i<k+1 ↔ i<k) by omega]

theorem flag_run {R l b ids S s x t k} (nd : ids.Nodup) (del : ids[t]?=some x)
    (fit : ids.length≤2^l) (room : 4*2^l+l+b+130<R) (kl : k≤l)
    (lv : s.mem 12=l) (bv : s.mem 13=b) (ln : s.mem 14=ids.length)
    (vk : s.mem 35=k) (vp : s.mem 36=t/2^k) (vw : s.mem 37=2^k) (vf : s.mem 38=PathBit ids S x t k)
    (bits : PartialBits s.mem l b ids S x (k+1)) :
    BRun R updateFlag s 8 (fun u => Changes FlagReg s u ∧ (k<l → u.mem 38 = PathBit ids S x t (k+1))) := by
  let p := t/2^k
  let j := sibling p
  have tlt := (List.getElem?_eq_some_iff.mp del).1
  have ple : p≤t := Nat.div_le_self ..
  have bound := Nat.pow_le_pow_right (by decide : 0<2) kl
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have one {u : NatState} : Val R u 1 1 := Val.lit (by omega : 1<R)
  have two {u : NatState} : Val R u 2 2 := Val.lit (by omega : 2<R)
  have flagle : PathBit ids S x t k ≤ 1 := occ_le_one ..
  have fk : Val R s (reg 35) k := .var (by decide) vk (by omega)
  have fl : Val R s (reg 12) l := .var (by decide) lv (by omega)
  have flag : Val R s (reg 38) (PathBit ids S x t k) := .var (by decide) vf (by omega)
  by_cases lt : k<l
  · by_cases lo : PathBit ids S x t k < 1
    · have low : PathBit ids S x t k=0 := by omega
      let u := s.put 40 j
      have pv : Val R s (reg 36) p := .var (by decide) vp (by omega)
      have js : j<R := by dsimp [j,sibling];split <;> omega
      have siblingStep : BEval R setSibling s 2 u := by
        by_cases even : p%2=0
        · have eq : j=p+1 := by simp [j,sibling,even]
          unfold u; rw [eq]
          exact (pv.bin .mod two).yes one (by change p%2<1;omega) ((pv.bin .add one).assign 40)
        · have eq : j=p-1 := by simp [j,sibling,even]
          unfold u; rw [eq]
          exact (pv.bin .mod two).no one (by change 1≤p%2;omega) ((pv.bin .sub one).assign 40)
      have fv : Val R u (reg 40) j := .var (by decide) (natPut_here ..) js
      have fw : Val R u (reg 37) (2^k) := .var (by decide) (by simpa [u,NatState.put] using vw) (by omega)
      have fn : Val R u (reg 14) ids.length := .var (by decide) (by simpa [u,NatState.put] using ln) (by omega)
      have parentEq : PathBit ids S x t (k+1)=occupied ids S k j := by rw [path_succ nd del,low,Nat.zero_max]
      by_cases good : j*2^k < ids.length
      · have val := bits k kl j good
        rw [if_pos (Nat.lt_succ_self _),occ_off_path nd del (Ne.symm (sibling_ne p))] at val
        have pu : u.mem (addr 6 l b (Nat.pair k j))=occupied ids S k j :=
          (natPut_other _ _ _ _ (by have := addr_ge 6 l b (Nat.pair k j);omega)).trans val
        have vk' : Val R u (reg 35) k := .var (by decide) (by simpa [u,NatState.put] using vk) (by omega)
        have lv' : Val R u (reg 12) l := .var (by decide) (by simpa [u,NatState.put] using lv) (by omega)
        have bv' : Val R u (reg 13) b := .var (by decide) (by simpa [u,NatState.put] using bv) (by omega)
        have addrJ := Val.addr (by omega : 128<R) (Val.lit (by omega : 6<R)) lv' bv' (vk'.bin .pair fv)
        have valJ := addrJ.load (addr_external ..) pu ((occ_le_one ..).trans_lt (by omega : 1<R))
        have copy : BEval R copySibling u 2 (u.put 38 (occupied ids S k j)) := (fv.bin .mul fw).yes fn good (valJ.assign 38)
        exact ⟨6,_,fk.yes fl lt (flag.yes one lo (.seq siblingStep (.seq copy (.skip _)))),
          by decide,((Changes.refl _).put (by decide)).put (by decide),fun _ => (natPut_here ..).trans parentEq.symm⟩
      · have no := occ_out (S := S) (Nat.le_of_not_gt good)
        have eq : u.mem 38=0 := by simpa [u,NatState.put] using vf.trans low
        exact ⟨5,u,fk.yes fl lt (flag.yes one lo (.seq siblingStep (.seq ((fv.bin .mul fw).no fn (Nat.le_of_not_gt good) (.skip _)) (.skip _)))),
          by decide,(Changes.refl _).put (by decide),fun _ => eq.trans (parentEq.trans no).symm⟩
    · have le := occ_le_one ids S k (sibling p)
      have eq := path_succ (S := S) nd del k
      exact ⟨2,s,fk.yes fl lt (flag.no one (Nat.le_of_not_gt lo) (.skip _)),by decide,Changes.refl _,
        fun _ => by rw [vf,eq]; change _ = max _ (occupied ids S k (sibling p));omega⟩
  · exact ⟨1,s,fk.no fl (Nat.le_of_not_gt lt) (.skip _),by decide,Changes.refl _,fun h => (lt h).elim⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev repairBits := cmds [.set 35 0,.set 36 (reg 25),.set 37 1,.set 38 0,bitLoop]

theorem repair_bits_run {R l b ids S s x t} (env : SeekInput R l b ids S s) (nd : ids.Nodup)
    (del : ids[t]?=some x) (slot : s.mem 25=t) :
    BRun R repairBits s (5+16*(l+1)) (fun z => Changes (BitWrite l b) s z ∧
      ∀ k ≤ l, ∀ j, j*2^k < ids.length → z.mem (addr 6 l b (Nat.pair k j))=occupied ids (S \ {x}) k j) := by
  let I := fun z : NatState =>
    let k := z.mem 35
    Changes (BitWrite l b) s z ∧ k ≤ l+1 ∧ z.mem 36=t/2^k ∧ z.mem 37=2^k ∧
      (k≤l → z.mem 38=PathBit ids S x t k) ∧ PartialBits z.mem l b ids S x k
  let pot := fun z : NatState => 1+16*(l+1-z.mem 35)
  have room := env.room;have fit := env.fits;have tlt := (List.getElem?_eq_some_iff.mp del).1
  let u := s.put 35 0
  let v := u.put 36 t
  let w := v.put 37 1
  let q := w.put 38 0
  have zero {z : NatState} : Val R z 0 0 := Val.lit (by omega : 0<R)
  have one {z : NatState} : Val R z 1 1 := Val.lit (by omega : 1<R)
  have two {z : NatState} : Val R z 2 2 := Val.lit (by omega : 2<R)
  have initial : I q := by
    have fq : Changes BitReg s q := ((((Changes.refl _).put (by decide)).put (by decide)).put (by decide)).put (by decide)
    have z35 : q.mem 35=0 := by simp [q,w,v,u,NatState.put]
    dsimp only [I]; rw [z35]
    refine ⟨fq.mono (fun _ x => Or.inl x),by omega,by simp [q,w,v,NatState.put],by simp [q,w,NatState.put],?_,?_⟩
    · intro _; simp [q,PathBit,erased_leaf nd del]
    · apply partial_regs _ fq
      intro k hk j hj; simpa using env.occupiedAt k hk j hj
  have startV : Val R u (reg 25) t := .var (by decide) (by simpa [u,NatState.put] using slot) (by omega)
  have work := while_bounded (R := R) (a := reg 35) (b := reg 12+1) (body := bitBody) I pot
    (fun z ⟨fr,kl,_,_,_,_⟩ => by
      have lv := (fr.keep _ (bit_reg (by decide : 12<35))).trans env.level
      exact ⟨smallReg (by decide) (by omega),smallReg (by decide) (by omega),one.small⟩)
    (fun z _ => by dsimp [pot];omega)
    (fun z ⟨fr,le,idx,wid,flag,data⟩ lt => by
      let k := z.mem 35
      have lv := (fr.keep _ (bit_reg (by decide : 12<35))).trans env.level
      have bv := (fr.keep _ (bit_reg (by decide : 13<35))).trans env.block
      have ln := (fr.keep _ (bit_reg (by decide : 14<35))).trans env.length
      have kl : k≤l := by change z.mem 35 < z.mem 12+1 at lt;dsimp [k];omega
      have pk : t/2^k ≤ t := Nat.div_le_self ..
      have wp := Nat.pow_le_pow_right (by decide : 0<2) kl
      have fl := flag kl
      have ub : PathBit ids S x t k ≤ 1 := occ_le_one ..
      let ptr := addr 6 l b (Nat.pair k (t/2^k))
      let a := z.put ptr (PathBit ids S x t k)
      have vkey := (Val.var (by decide : 35<64) (rfl : z.mem 35=k) (by omega : k<R)).bin .pair
        (Val.var (by decide : 36<64) idx (by omega : t/2^k<R))
      have address := Val.addr (by omega : 128<R) (Val.lit (by omega : 6<R)) (.var (by decide : 12<64) lv (by omega))
        (.var (by decide : 13<64) bv (by omega)) vkey
      have wr : BEval R (cfWrite 6 (.bin .pair (reg 35) (reg 36)) (reg 38)) z 1 a :=
        address.store (.var (by decide) fl (by change PathBit ids S x t k<R;omega)) (addr_external ..)
      have incData : PartialBits a.mem l b ids S x (k+1) := partial_write nd del data
      have same (r : ℕ) (h : r<64) : a.mem r=z.mem r :=
        natPut_other _ _ _ _ (by have := addr_ge 6 l b (Nat.pair k (t/2^k));unfold ptr;omega)
      have wrFlag := flag_run nd del fit room kl ((same _ (by decide)).trans lv) ((same _ (by decide)).trans bv)
        ((same _ (by decide)).trans ln) (same _ (by decide)) ((same _ (by decide)).trans idx)
        ((same _ (by decide)).trans wid) ((same _ (by decide)).trans fl) incData
      obtain ⟨n,y,he,hn,fy,newflag⟩ := wrFlag
      have fy35 := (fy.keep 35 (by decide)).trans (same 35 (by decide))
      have fy36 := (fy.keep 36 (by decide)).trans ((same 36 (by decide)).trans idx)
      have fy37 := (fy.keep 37 (by decide)).trans ((same 37 (by decide)).trans wid)
      let y₁ := y.put 35 (k+1)
      let y₂ := y₁.put 36 (t/2^(k+1))
      let y₃ := y₂.put 37 (2^(k+1))
      have w₁ : BEval R (incr 35) y 1 y₁ := ((Val.var (by decide : 35<64) fy35 (by change k<R;omega)).bin .add one).assign _
      have vv : Val R y₁ (reg 36) (t/2^k) := .var (by decide) (by simpa [y₁,NatState.put] using fy36) (by omega)
      have w₂ : BEval R (.set 36 (reg 36/2)) y₁ 1 y₂ := by
        unfold y₂;rw [ancestor_index];exact (vv.bin .div two).assign 36
      have vw : Val R y₂ (reg 37) (2^k) := .var (by decide) (by simpa [y₂,y₁,NatState.put] using fy37) (by omega)
      have w₃ : BEval R (.set 37 (2*reg 37)) y₂ 1 y₃ := by
        unfold y₃;rw [show 2^(k+1)=2*2^k by ring];exact (two.bin .mul vw).assign _
      have f₃ : Changes BitReg a y₃ := ((((fy.mono fun r (e : FlagReg r) => by rcases e with rfl|rfl <;> decide)).put
        (by decide)).put (by decide)).put (by decide)
      have levelNext : y₃.mem 35=k+1 := by simp [y₃,y₂,y₁,NatState.put]
      have inv : I y₃ := by
        dsimp only [I]; rw [levelNext]
        refine ⟨(fr.put (Or.inr ⟨_,rfl⟩)).trans (f₃.mono fun _ x => Or.inl x),by omega,
          by simp [y₃,y₂,NatState.put],natPut_here ..,?_,partial_regs incData f₃⟩
        intro valid; simpa [y₃,y₂,y₁,NatState.put] using newflag (by omega)
      refine ⟨1+(n+(1+(1+(1+0)))),y₃,.seq wr (.seq he (.seq w₁ (.seq w₂ (.seq w₃ (.skip _))))),inv,?_⟩
      change _ + (1+16*(l+1-y₃.mem 35)) ≤ 1+16*(l+1-k)
      rw [levelNext];omega) q initial
  obtain ⟨n,z,he,hn,⟨fr,le,_,_,_,bits⟩,stop⟩ := work
  have lv := (fr.keep _ (bit_reg (by decide : 12<35))).trans env.level
  change z.mem 12+1 ≤ z.mem 35 at stop
  refine ⟨1+(1+(1+(1+(n+0)))),z,.seq (zero.assign _) (.seq (startV.assign _) (.seq (one.assign _) (.seq (zero.assign _) (.seq he (.skip _))))),?_,
    fr,fun k hk j hj => ?_⟩
  · simp [pot,q,w,v,u,NatState.put] at hn;omega
  · simpa [show k<z.mem 35 by omega] using bits k hk j hj

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

structure NodeRep (m : ℕ → ℕ) (ids : List ℕ) (S : Set ℕ) (l b : ℕ) : Prop where
  slots : ∀ j i, ids[j]?=some i → m (addr 3 l b j)=i ∧ m (addr 4 l b i)=j
  threads : NodeThreads m ids S l b
  bits : ∀ k ≤ l, ∀ j, j*2^k < ids.length → m (addr 6 l b (Nat.pair k j))=occupied ids S k j

def NodeWrites (l b a : ℕ) := 26≤a ∧ a≤41 ∨ ∃ f j, (f=5 ∨ f=6) ∧ a=addr f l b j

theorem node_safe_reg {l b r} (h : r<26 ∨ 41<r ∧ r<128) : ¬NodeWrites l b r := by
  rintro (rng|⟨f,j,_,eq⟩)
  · omega
  · have := addr_ge f l b j;omega

theorem node_write_away {l b f k c j} (h : (f≠5 ∧ f≠6) ∨ k≠l ∨ c≠b) : ¬NodeWrites l b (addr f k c j) := by
  rintro (rng|⟨g,i,diff,same⟩)
  · have := addr_ge f k c j;omega
  · obtain ⟨eq₁,eq₂,eq₃,_⟩ := addr_eq.mp same; rcases diff with _|_ <;> omega

theorem NodeRep.congr {m n ids S l b} (h : NodeRep m ids S l b)
    (keep : ∀ f j, 3≤f → f≤6 → n (addr f l b j)=m (addr f l b j)) : NodeRep n ids S l b := by
  refine ⟨fun j i opt => ?_,fun j live => (keep 5 j (by decide) (by decide)).trans (h.threads j live),
    fun k hk j hj => (keep 6 _ (by decide) (by decide)).trans (h.bits k hk j hj)⟩
  rw [keep 3 _ (by decide) (by decide),keep 4 _ (by decide) (by decide)]; exact h.slots j i opt

theorem NodeRep.remove_absent {m ids S l b x} (h : NodeRep m ids S l b) (absent : x∉ids) :
    NodeRep m ids (S \ {x}) l b := by
  have same (j) : LiveAt ids (S \ {x}) j ↔ LiveAt ids S j := by
    constructor
    · rintro ⟨i,opt,mem⟩; exact ⟨i,opt,mem.1⟩
    · rintro ⟨i,opt,mem⟩; exact ⟨i,opt,mem,fun eq => absent (eq ▸ List.mem_of_getElem? opt)⟩
  refine ⟨h.slots,?_,?_⟩
  · intro j lj
    obtain ⟨z,hz⟩ := nearest_exists ids S true (j+1)
    have nz : Nearest ids (S \ {x}) true (j+1) z := ⟨hz.bound,
      fun lt => ⟨(same _).mpr (hz.live lt).1,(hz.live lt).2⟩,fun i hi => hz.first _ ((same _).mp hi)⟩
    rw [h.threads j ((same _).mp lj),next_nearest hz,next_nearest nz]
  · intro k hk j hj; rw [h.bits k hk j hj]
    apply occ_eq_of_iff; simp only [HasLive,same]

theorem catalog_members {pts : Points} (l b i : ℕ) :
    i∈catalog pts l b ↔ i<pts.length ∧ (xOrder pts).idxOf i/2^l=b := by
  rw [← radix_bucket_correct]
  simp [Radix.yStream,Radix.byKey,Radix.bucketID,xOrder_ids]
  intro _; exact decide_eq_true_iff

theorem erase_slot_run {R l b ids S s x t} (env : SeekInput R l b ids S s) (h : NodeRep s.mem ids S l b)
    (nd : ids.Nodup) (del : ids[t]?=some x) (live : x∈S) (items : ∀ i ∈ ids, i+1<R) (slot : s.mem 25=t) :
    BRun R eraseSlot s (66*(l+1)) (fun v => Changes (NodeWrites l b) s v ∧ NodeRep v.mem ids (S \ {x}) l b) := by
  obtain ⟨n,u,he,hn,fu,links⟩ := repair_thread_run env h.threads nd del live items slot
  have eu : SeekInput R l b ids S u := by
    refine ⟨(fu.keep _ (thread_reg (by decide))).trans env.level,(fu.keep _ (thread_reg (by decide))).trans env.block,
      (fu.keep _ (thread_reg (by decide))).trans env.length,env.fits,env.room,?_⟩
    intro k hk j hj; rw [fu.keep _ (thread_old (Or.inl (by decide)))];exact h.bits k hk j hj
  obtain ⟨j,v,hr,bj,fv,bits⟩ := repair_bits_run eu nd del ((fu.keep _ (thread_reg (by decide))).trans slot)
  have fnode : Changes (NodeWrites l b) s v := by
    refine (fu.mono ?_).trans (fv.mono ?_)
    · rintro a (rfl|reg|⟨i,rfl⟩)
      · exact Or.inl (by decide)
      · rcases reg with rfl|rng <;> exact Or.inl (by omega)
      · exact Or.inr ⟨5,i,Or.inl rfl,rfl⟩
    · rintro a (rng|⟨i,rfl⟩)
      · unfold BitReg at rng; exact Or.inl (by omega)
      · exact Or.inr ⟨6,i,Or.inr rfl,rfl⟩
  refine ⟨n+j,v,.seq he hr,by omega,fnode,⟨?_,?_,bits⟩⟩
  · intro i id opt
    rw [fnode.keep _ (node_write_away (Or.inl (by decide))),fnode.keep _ (node_write_away (Or.inl (by decide)))]
    exact h.slots i id opt
  · intro i hi; rw [← links i hi]
    apply fv.keep
    rintro (rng|⟨j,eq⟩)
    · have := addr_ge 5 l b i;unfold BitReg at rng;omega
    · have := (addr_eq.mp eq).1;omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open Expr (reg)

def levelSet (S : Set ℕ) (x done k : ℕ) := if k<done then S \ {x} else S

structure PathLayout (pts : Points) (S : Set ℕ) (x done : ℕ) (m : ℕ → ℕ) : Prop where
  length : m 4=pts.length
  coords : ∀ i < pts.length, m (addr 0 0 0 i)=(point pts i).1 ∧ m (addr 1 0 0 i)=(point pts i).2.1
  rank : ∀ j i, (xOrder pts)[j]?=some i → m (addr 2 0 0 i)=j
  nodes : ∀ k ≤ height pts.length, ∀ b, b*2^k<pts.length →
    NodeRep m (catalog pts k b) (levelSet S x done k) k b

theorem Layout.node {m pts S} (h : Layout m pts S) {k b} (hk : k≤height pts.length) (hb : b*2^k<pts.length) :
    NodeRep m (catalog pts k b) S k b := by
  obtain ⟨slots,bits⟩ := h.2.2.2 k hk b hb
  exact ⟨fun j i opt => ⟨(slots j i opt).1,(slots j i opt).2.1⟩,
    fun j ⟨i,opt,live⟩ => (slots j i opt).2.2 live,bits⟩

theorem initialPath {m pts S x} (h : Layout m pts S) : PathLayout pts S x 0 m :=
  ⟨h.1,h.2.1,h.2.2.1,fun k hk b hb => by simpa [levelSet] using h.node hk hb⟩

theorem finalPath {m pts S x} (h : PathLayout pts S x (height pts.length+1) m) : Layout m pts (S \ {x}) := by
  refine ⟨h.length,h.coords,h.rank,?_⟩
  intro k hk b hb
  have node : NodeRep m (catalog pts k b) (S \ {x}) k b := by
    simpa [levelSet,show k<height pts.length+1 by omega] using h.nodes k hk b hb
  exact ⟨fun j i opt => ⟨(node.slots j i opt).1,(node.slots j i opt).2,
    fun live => node.threads j ⟨i,opt,live⟩⟩,node.bits⟩

theorem PathLayout.put {s : NatState} {pts S x done r v} (h : PathLayout pts S x done s.mem)
    (hr : r<64) (ne : r≠4) : PathLayout pts S x done (s.put r v).mem := by
  have cell (f l b j) := natPut_other s r (addr f l b j) v (by have := addr_ge f l b j;omega)
  exact ⟨(natPut_other s r 4 v (Ne.symm ne)).trans h.length,fun i hi => by simpa only [cell] using h.coords i hi,
    fun j i opt => (cell ..).trans (h.rank j i opt),fun k hk b hb => (h.nodes k hk b hb).congr (fun _ _ _ _ => cell ..)⟩

theorem PathLayout.after {s t : NatState} {pts S x l b} (h : PathLayout pts S x l s.mem)
    (idx : (xOrder pts).idxOf x/2^l=b) (fr : Changes (NodeWrites l b) s t)
    (node : NodeRep t.mem (catalog pts l b) (S \ {x}) l b) : PathLayout pts S x (l+1) t.mem := by
  have cell (f) (hf : f<5) (k c j) := fr.keep (addr f k c j) (node_write_away (Or.inl (by omega)))
  refine ⟨(fr.keep 4 (node_safe_reg (by decide))).trans h.length,fun i hi => by
    rw [cell 0 (by decide),cell 1 (by decide)];exact h.coords i hi,fun j i opt => (cell 2 (by decide) ..).trans (h.rank j i opt),?_⟩
  intro k hk c hc
  by_cases eq : k=l
  · subst k
    simp only [levelSet,Nat.lt_succ_self,if_true]
    by_cases same : c=b
    · exact same ▸ node
    · have old := (h.nodes l hk c hc).congr (n := t.mem) (fun f j _ _ => fr.keep _ (node_write_away (Or.inr (Or.inr same))))
      simp [levelSet] at old
      exact old.remove_absent (fun mem => same (((catalog_members ..).mp mem).2.symm.trans idx))
  · have old := (h.nodes k hk c hc).congr (n := t.mem) (fun f j _ _ => fr.keep _ (node_write_away (Or.inr (Or.inl eq))))
    simpa [levelSet,show (k<l+1)=(k<l) by apply propext;omega] using old

theorem cap_room (σ : ℕ) : 32*(σ+1)+256 < cap σ := by
  have p := Nat.pow_le_pow_right (n:=σ+3) (by omega) (by decide : 6≤8)
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5),Nat.zero_le (σ^6)] :
    32*(σ+1)+256 < (σ+3)^6) p

abbrev eraseAdvance := Cmd.ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8),incr 12]) (.set 21 0)
abbrev eraseLoop := Cmd.whileLt 0 (reg 21) (cmds [.set 13 (reg 51/reg 8),
  .set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)),.set 25 (cf 4 (reg 50)),eraseSlot,eraseAdvance])

theorem erase_level {pts σ S x l s} (hw : BoundedWords (pointWords pts) σ) (hx : x<pts.length)
    (live : x∈S) (hl : l≤height pts.length) (wid : 2^l≤2*(pts.length+1))
    (p : PathLayout pts S x l s.mem) (rl : s.mem 12=l) (rw₈ : s.mem 8=2^l)
    (rx : s.mem 50=x) (rank : s.mem 51=(xOrder pts).idxOf x) :
    ∃ n t, (∀ (tail : Cmd) u j, BEval (cap σ) tail t j u →
      BEval (cap σ) (.seq (.set 13 (reg 51/reg 8)) (.seq (.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8)))
        (.seq (.set 25 (cf 4 (reg 50))) (.seq eraseSlot tail)))) s (1+(1+(1+(n+j)))) u) ∧
    n≤66*(l+1) ∧ PathLayout pts S x (l+1) t.mem ∧
    (∀ i, i=8 ∨ i=12 ∨ i=21 ∨ i=50 ∨ i=51 → t.mem i=s.mem i) ∧ t.input=s.input := by
  let r := (xOrder pts).idxOf x
  let b := r/2^l
  let ids := catalog pts l b
  let z := ids.idxOf x
  have rm := xOrder_ids.mpr hx
  have ri : r<pts.length := by simpa [r] using List.idxOf_lt_length_iff.mpr rm
  have bi : b*2^l<pts.length := (Nat.div_mul_le_self r _).trans_lt ri
  have bl : b<pts.length := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans_lt bi
  have im : x∈ids := (catalog_members ..).mpr ⟨hx,rfl⟩
  have iz : ids[z]?=some x := List.getElem?_idxOf im
  have zb : z < ids.length := (List.getElem?_eq_some_iff.mp iz).1
  have il : ids.length=min (2^l) (pts.length-b*2^l) := catalog_length ..
  have fit : ids.length≤2^l := il.trans_le (min_le_left ..)
  have size := (words_point_le hw).1; have base := cap_room σ;have ll := Nat.lt_two_pow_self (n:=l)
  let a := s.put 13 b
  let u := a.put 14 ids.length
  let v := u.put 25 z
  have pa : PathLayout pts S x l a.mem := p.put (by decide) (by decide)
  have pu : PathLayout pts S x l u.mem := pa.put (by decide) (by decide)
  have pv : PathLayout pts S x l v.mem := pu.put (by decide) (by decide)
  have nu : NodeRep u.mem ids S l b := by simpa [levelSet] using pu.nodes l hl b bi
  have nv : NodeRep v.mem ids S l b := by simpa [levelSet] using pv.nodes l hl b bi
  have va : Val (cap σ) s (reg 51) r := .var (by decide) rank (by omega)
  have vw : Val (cap σ) s (reg 8) (2^l) := .var (by decide) rw₈ (by omega)
  have w : Val (cap σ) a (reg 8) (2^l) := .var (by decide) (by simpa [a,NatState.put] using rw₈) (by omega)
  have count : Val (cap σ) a (reg 4) pts.length := .var (by decide) pa.length (by omega)
  have block : Val (cap σ) a (reg 13) b := .var (by decide) (natPut_here ..) (by omega)
  have len : BEval (cap σ) (.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8))) a 1 u := by
    change BEval _ _ _ _ (a.put 14 ids.length)
    rw [il]
    exact (w.bin .min (count.bin .sub (block.bin .mul w))).assign 14
  have vl : Val (cap σ) u (reg 12) l := .var (by decide) (by simpa [u,a,NatState.put] using rl) (by omega)
  have vb : Val (cap σ) u (reg 13) b := .var (by decide) (by simp [u,a,NatState.put]) (by omega)
  have vx : Val (cap σ) u (reg 50) x := .var (by decide) (by simpa [u,a,NatState.put] using rx) (by omega)
  have slot := (Val.addr (by omega) (Val.lit (by omega : 4<cap σ)) vl vb vx).load (addr_external ..) (nu.slots z x iz).2 (by omega)
  have env : SeekInput (cap σ) l b ids S v := ⟨by simpa [v,NatState.put] using (show u.mem 12 = l from vl.eval),by simp [v,u,a,NatState.put],
    by simp [v,u,NatState.put],fit,by omega,nv.bits⟩
  obtain ⟨n,t,he,hn,ft,rep⟩ := erase_slot_run env nv (catalog_nodup ..) iz live
    (fun i hi => by have := catalog_mem_lt hi;omega) (natPut_here ..)
  refine ⟨n,t,fun tail u j run => .seq ((va.bin .div vw).assign 13) (.seq len (.seq (slot.assign 25) (.seq he run))),
    hn,pv.after (b:=b) rfl ft rep,?_,ft.input⟩
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rw [ft.keep _ (node_safe_reg (by decide))] <;> simp [v,u,a,NatState.put]

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem erase_loop_run {pts σ S x l s} (hw : BoundedWords (pointWords pts) σ) (hx : x<pts.length)
    (live : x∈S) (hl : l≤height pts.length) (wid : 2^l≤2*(pts.length+1))
    (p : PathLayout pts S x l s.mem) (rl : s.mem 12=l) (rw₈ : s.mem 8=2^l)
    (rx : s.mem 50=x) (rank : s.mem 51=(xOrder pts).idxOf x) (go : s.mem 21=1) :
    BRun (cap σ) eraseLoop s (1+(height pts.length+1-l)*(75*H pts.length)) (fun t =>
      Layout t.mem pts (S \ {x}) ∧ t.input=s.input) := by
  obtain ⟨n,t,seq,hn,pt,ft,inp⟩ := erase_level hw hx live hl wid p rl rw₈ rx rank
  have size := (words_point_le hw).1; have base := cap_room σ;have ll := Nat.lt_two_pow_self (n:=l)
  have vt8 := (ft 8 (by simp)).trans rw₈
  have vt12 := (ft 12 (by simp)).trans rl
  have vt21 := (ft 21 (by simp)).trans go
  have vt50 := (ft 50 (by simp)).trans rx
  have vt51 := (ft 51 (by simp)).trans rank
  have vw : Val (cap σ) t (reg 8) (2^l) := .var (by decide) vt8 (by omega)
  have vn : Val (cap σ) t (reg 4) pts.length := .var (by decide) pt.length (by omega)
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  have flag : Val (cap σ) s (reg 21) 1 := .var (by decide) go (by omega)
  have pos : (0 : Expr).eval s.mem < (reg 21).eval s.mem := by change 0<s.mem 21;omega
  have hh : l+1≤H pts.length := by unfold H;omega
  by_cases lt : 2^l < pts.length
  · let u := t.put 8 (2^(l+1))
    let v := u.put 12 (l+1)
    have less : l<height pts.length := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (lt.trans_le (le_max_right ..))
    have wr8 : BEval (cap σ) (.set 8 (2*reg 8)) t 1 u := by
      have h := ((Val.lit (by omega : 2<cap σ)).bin .mul vw).assign 8
      change BEval (cap σ) (.set 8 (2*reg 8)) t 1 (t.put 8 (2*2^l)) at h
      simpa [u,pow_succ,Nat.mul_comm] using h
    have vl : Val (cap σ) u (reg 12) l := .var (by decide) (by simpa [u,NatState.put] using vt12) (by omega)
    have adv : BEval (cap σ) eraseAdvance t 3 v := vw.yes vn lt (.seq wr8 (.seq ((vl.bin .add (Val.lit (by omega : 1<cap σ))).assign _) (.skip _)))
    have pv : PathLayout pts S x (l+1) v.mem := (pt.put (r:=8) (by decide) (by decide)).put (by decide) (by decide)
    obtain ⟨j,z,hj,bj,pz,endInput⟩ := erase_loop_run (s:=v) (l:=l+1) hw hx live less (by rw [pow_succ];omega) pv
      (natPut_here ..) (by simp [v,u,NatState.put]) (by simpa [v,u,NatState.put] using vt50)
      (by simpa [v,u,NatState.put] using vt51) (by simpa [v,u,NatState.put] using vt21)
    refine ⟨_,z,.more ⟨zero.small,flag.small⟩ pos (seq _ _ _ (.seq adv (.skip _))) hj,?_,pz,endInput.trans inp⟩
    rw [show height pts.length+1-l = (height pts.length+1-(l+1))+1 by omega,Nat.add_mul,one_mul];omega
  · have eq : l=height pts.length := by
      apply Nat.le_antisymm hl
      exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (max_le (Nat.two_pow_pos _) (Nat.le_of_not_gt lt))
    let u := t.put 21 0
    have adv : BEval (cap σ) eraseAdvance t 2 u := vw.no vn (Nat.le_of_not_gt lt) (zero.assign _)
    have flag0 : Val (cap σ) u (reg 21) 0 := .var (by decide) (natPut_here ..) (by omega)
    have stop : BEval (cap σ) eraseLoop u 1 u := .stop ⟨zero.small,flag0.small⟩ (by change u.mem 21≤0;simp [u])
    refine ⟨_,u,.more ⟨zero.small,flag.small⟩ pos (seq _ _ _ (.seq adv (.skip _))) stop,?_,finalPath (eq ▸ pt.put (r:=21) (by decide) (by decide)),inp⟩
    rw [eq];simp;omega
termination_by height pts.length-l
decreasing_by omega

theorem deletion_trace_verified : EraseTrace := by
  refine ⟨82,?_⟩
  intro pts S x σ s subset live hw _ input layout
  have inside : x<pts.length := subset live
  have size := (words_point_le hw).1;have base := cap_room σ
  let r := (xOrder pts).idxOf x
  have mem := xOrder_ids.mpr inside
  have bound : r<pts.length := by simpa [r] using List.idxOf_lt_length_iff.mpr mem
  have opt : (xOrder pts)[r]?=some x := List.getElem?_idxOf mem
  let a : NatState := {s.put 50 x with input:=[]}
  let b := a.put 51 r
  let c := b.put 12 0
  let d := c.put 8 1
  let e := d.put 21 1
  have pa : PathLayout pts S x 0 a.mem := (initialPath layout).put (s:=s) (r:=50) (by decide) (by decide)
  have pe : PathLayout pts S x 0 e.mem := (((pa.put (r:=51) (by decide) (by decide)).put (r:=12) (by decide) (by decide)).put (r:=8) (by decide) (by decide)).put (by decide) (by decide)
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  have one {t : NatState} : Val (cap σ) t 1 1 := Val.lit (by omega : 1<cap σ)
  have vx : Val (cap σ) a (reg 50) x := .var (by decide) (by simp [a,NatState.put]) (by omega)
  have vr := (Val.addr (by omega) (Val.lit (by omega : 2<cap σ)) zero zero vx).load (addr_external ..) (pa.rank r x opt) (by omega)
  obtain ⟨n,t,he,hn,rep,endIn⟩ := erase_loop_run (l:=0) hw inside live (Nat.zero_le _) (by simp;omega) pe
    (by simp [e,d,c,NatState.put]) (by simp [e,d,NatState.put]) (by simp [e,d,c,b,a,NatState.put])
    (by simp [e,d,c,b,NatState.put,r]) (natPut_here ..)
  refine ⟨_,t,.seq (.read input (by omega)) (.seq (vr.assign _) (.seq (zero.assign _) (.seq (one.assign _) (.seq (one.assign _) (.seq he (.skip _)))))),?_,endIn,rep⟩
  simp only [Nat.sub_zero] at hn
  unfold H at hn ⊢
  nlinarith [Nat.zero_le ((height pts.length)^2)]

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : EraseTrace := by
  exact deletion_trace_verified
