-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.sort_identifiers_by_x
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:55:16.054586+00:00
-- url     : https://prove2.me/submissions/e25c8e0f-1f2b-4704-86c9-e3129ad27647

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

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
namespace DynApproxIdx.Main.RangeTree

section Merge
variable {α : Type} (key : α → ℕ)

private abbrev precedes (a b : α) : Bool := decide (key a ≤ key b)

/-- Stable merge is associative. Equality of keys favors the earlier run. -/
private theorem merge_assoc_keys (xs ys zs : List α) :
    (xs.merge ys (precedes key)).merge zs (precedes key) =
      xs.merge (ys.merge zs (precedes key)) (precedes key) := by
  match xs, ys, zs with
  | [], _, _ => simp
  | _, [], _ => simp
  | _, _, [] => simp
  | x :: xs, y :: ys, z :: zs =>
    by_cases hxy : key x ≤ key y
    · by_cases hyz : key y ≤ key z
      · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxy.trans hyz] using
          congrArg (List.cons x) (merge_assoc_keys xs (y :: ys) (z :: zs))
      · by_cases hxz : key x ≤ key z
        · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
            congrArg (List.cons x) (merge_assoc_keys xs (y :: ys) (z :: zs))
        · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
            congrArg (List.cons z) (merge_assoc_keys (x :: xs) (y :: ys) zs)
    · by_cases hyz : key y ≤ key z
      · simpa [List.cons_merge_cons, precedes, hxy, hyz] using
          congrArg (List.cons y) (merge_assoc_keys (x :: xs) ys (z :: zs))
      · have hxz : ¬ key x ≤ key z := by omega
        simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
          congrArg (List.cons z) (merge_assoc_keys (x :: xs) (y :: ys) zs)
termination_by xs.length + ys.length + zs.length

private def mergeFold (xs : List α) : List α :=
  xs.foldr (fun a tail => [a].merge tail (precedes key)) []

private theorem mergeFold_append (xs ys : List α) :
    mergeFold key (xs ++ ys) = (mergeFold key xs).merge (mergeFold key ys) (precedes key) := by
  induction xs with
  | nil => simp [mergeFold]
  | cons a xs ih =>
    change [a].merge (mergeFold key (xs ++ ys)) _ = ([a].merge (mergeFold key xs) _).merge _ _
    rw [ih, merge_assoc_keys]

private theorem mergeSort_eq_fold (xs : List α) : xs.mergeSort (precedes key) = mergeFold key xs := by
  match xs with
  | [] => simp [mergeFold]
  | [a] => simp [mergeFold]
  | a :: b :: xs =>
    rw [List.mergeSort]
    simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
    rw [mergeSort_eq_fold, mergeSort_eq_fold, ← mergeFold_append, List.take_append_drop]
termination_by xs.length
decreasing_by all_goals simp; omega

theorem mergeSort_append_keys (xs ys : List α) :
    (xs ++ ys).mergeSort (fun a b => decide (key a ≤ key b)) =
      (xs.mergeSort (fun a b => decide (key a ≤ key b))).merge
        (ys.mergeSort (fun a b => decide (key a ≤ key b))) (fun a b => decide (key a ≤ key b)) := by
  change (xs ++ ys).mergeSort (precedes key) = (xs.mergeSort (precedes key)).merge _ _
  rw [mergeSort_eq_fold, mergeSort_eq_fold, mergeSort_eq_fold, mergeFold_append]

end Merge

/-- Adjacent dyadic runs merge in linear time even when the last run is truncated. -/
theorem catalog_parent (pts : Points) (l b : ℕ) :
    catalog pts (l+1) b = (catalog pts l (2*b)).merge (catalog pts l (2*b+1))
      (fun i j => decide ((point pts i).2.1 ≤ (point pts j).2.1)) := by
  let m := 2^l
  let xs := (xOrder pts).drop (2*b*m)
  have cut : (xs.take (m+m)) = xs.take m ++ (xs.drop m).take m := by
    rw [List.take_drop (l := xs) (i := m) (j := m)]
    simpa [List.take_take] using (List.take_append_drop m (xs.take (m+m))).symm
  have b0 : b * 2^(l+1) = 2*b*m := by dsimp [m]; ring
  have b1 : (2*b+1)*m = 2*b*m+m := by ring
  unfold catalog
  rw [b0]
  change (xs.take (2^(l+1))).mergeSort _ = ((xs.take m).mergeSort _).merge _ _
  have hm : 2^(l+1) = m+m := by dsimp [m]; ring
  rw [hm, cut, mergeSort_append_keys]
  simp [xs, List.drop_drop, b1, m]

end DynApproxIdx.Main.RangeTree
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev stableMerge (key : ℕ → ℕ) (xs ys : List ℕ) :=
  xs.merge ys (fun a b => decide (key a ≤ key b))

/-- The caller owns the source arrays and the growing destination prefix.
The four cursor registers are private to the merge. -/
structure MergeSpec (R : ℕ) (xs ys : List ℕ) (k : ℕ → ℕ) (nl nr : Expr)
    (left right key : Expr → Expr) (emit : Expr → Expr → Cmd)
    (I : List ℕ → NatState → Prop) : Prop where
  room : xs.length + ys.length < R
  two : 1 < R
  scratch : ∀ p s r v, I p s → 30 ≤ r → r ≤ 33 → I p (s.put r v)
  lengths : ∀ p s, I p s → nl.eval s.mem = xs.length ∧ nr.eval s.mem = ys.length ∧
    nl.small R s.mem ∧ nr.small R s.mem
  readLeft : ∀ p s, I p s → ∀ h : s.mem 30 < xs.length,
    let e := left (reg 30)
    e.eval s.mem = xs[s.mem 30] ∧ e.small R s.mem ∧
      (key e).eval s.mem = k xs[s.mem 30] ∧ (key e).small R s.mem
  readRight : ∀ p s, I p s → ∀ h : s.mem 31 < ys.length,
    let e := right (reg 31)
    e.eval s.mem = ys[s.mem 31] ∧ e.small R s.mem ∧
      (key e).eval s.mem = k ys[s.mem 31] ∧ (key e).small R s.mem
  append : ∀ p s, I p s → s.mem 32 = p.length → p.length < xs.length+ys.length →
    s.mem 33 ∈ xs ++ ys → ∃ t, BEval R (emit (reg 32) (reg 33)) s 1 t ∧
      I (p ++ [s.mem 33]) t ∧ (∀ r, 30 ≤ r → r ≤ 32 → t.mem r = s.mem r)

private theorem drop_left {k : ℕ → ℕ} {xs ys : List ℕ} {i j : ℕ}
    (hi : i < xs.length) (h : ∀ hj : j < ys.length, k xs[i] ≤ k ys[j]) :
    stableMerge k (xs.drop i) (ys.drop j) =
      xs[i] :: stableMerge k (xs.drop (i+1)) (ys.drop j) := by
  rw [List.drop_eq_getElem_cons hi]
  by_cases hj : j < ys.length
  · rw [List.drop_eq_getElem_cons hj]
    simp only [stableMerge, List.cons_merge_cons, h hj, decide_true, if_true]
  · simp [List.drop_eq_nil_of_le (by omega : ys.length ≤ j),stableMerge]

private theorem drop_right {k : ℕ → ℕ} {xs ys : List ℕ} {i j : ℕ}
    (hj : j < ys.length) (h : ∀ hi : i < xs.length, k ys[j] < k xs[i]) :
    stableMerge k (xs.drop i) (ys.drop j) =
      ys[j] :: stableMerge k (xs.drop i) (ys.drop (j+1)) := by
  rw [List.drop_eq_getElem_cons hj]
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi]
    simp only [stableMerge, List.cons_merge_cons, Nat.not_le_of_lt (h hi), decide_false, Bool.false_eq_true, if_false]
  · simp [List.drop_eq_nil_of_le (by omega : xs.length ≤ i),stableMerge]

private def takeItem (r : ℕ) (e : Expr) := cmds [.set 33 e, incr r]
private def pickItem (nl nr : Expr) (left right key : Expr → Expr) :=
  let L := takeItem 30 (left (reg 30))
  let T := takeItem 31 (right (reg 31))
  Cmd.ifLt (reg 30) nl (.ifLt (reg 31) nr
    (.ifLt (key (right (reg 31))) (key (left (reg 30))) T L) L) T

private theorem takeItem_run {r R} {s : NatState} {e : Expr} (hr : r = 30 ∨ r = 31)
    (re : e.small R s.mem) (ri : s.mem r < R) (one : 1 < R) :
    BEval R (takeItem r e) s 2 ((s.put 33 (e.eval s.mem)).put r (s.mem r+1)) := by
  have ne : r ≠ 33 := by omega
  have eq := natPut_other s 33 r (e.eval s.mem) ne
  have inc : BEval R (incr r) (s.put 33 (e.eval s.mem)) 1
      ((s.put 33 (e.eval s.mem)).put r (s.mem r+1)) := by
    have small : (reg r+1).small R (s.put 33 (e.eval s.mem)).mem :=
      ⟨⟨Or.inl (by omega),eq ▸ ri⟩,one⟩
    have value : (reg r+1).eval (s.put 33 (e.eval s.mem)).mem = s.mem r+1 := congrArg (·+1) eq
    simpa only [incr,value] using (Executes.set (testOK := fun s a b => a.small R s.mem ∧ b.small R s.mem)
      (readOK := fun x => x<R) (check := fun s e => e.small R s.mem) (r := r) small)
  exact .seq (.set re) (.seq inc (.skip _))

private structure Picked (k : ℕ → ℕ) (xs ys : List ℕ) (s t : NatState) : Prop where
  left_le : t.mem 30 ≤ xs.length
  right_le : t.mem 31 ≤ ys.length
  step : t.mem 30 + t.mem 31 = s.mem 30 + s.mem 31 + 1
  index : t.mem 32 = s.mem 32
  member : t.mem 33 ∈ xs ++ ys
  tail : stableMerge k (xs.drop (s.mem 30)) (ys.drop (s.mem 31)) =
    t.mem 33 :: stableMerge k (xs.drop (t.mem 30)) (ys.drop (t.mem 31))

private theorem pickItem_run {R xs ys k nl nr left right key emit I}
    (sp : MergeSpec R xs ys k nl nr left right key emit I)
    {p s} (env : I p s) (il : s.mem 30 ≤ xs.length) (ir : s.mem 31 ≤ ys.length)
    (inside : s.mem 30 + s.mem 31 < xs.length + ys.length) :
    ∃ n t, BEval R (pickItem nl nr left right key) s n t ∧ n ≤ 5 ∧ I p t ∧ Picked k xs ys s t := by
  obtain ⟨hl,hr,sl,sr⟩ := sp.lengths p s env
  have room := sp.room
  have r30 : (reg 30).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have r31 : (reg 31).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have doL (hi : s.mem 30 < xs.length) (h : ∀ hj : s.mem 31 < ys.length, k xs[s.mem 30] ≤ k ys[s.mem 31]) :
      ∃ t, BEval R (takeItem 30 (left (reg 30))) s 2 t ∧ I p t ∧ Picked k xs ys s t := by
    obtain ⟨val,small,_,_⟩ := sp.readLeft p s env hi
    have exec := takeItem_run (r := 30) (Or.inl rfl) small r30.2 sp.two
    refine ⟨_,exec,sp.scratch _ _ _ _ (sp.scratch _ _ _ _ env (by decide) (by decide)) (by decide) (by decide),?_⟩
    constructor <;> simp [NatState.put, val]
    · omega
    · exact ir
    · omega
    · exact drop_left hi h
  have doR (hj : s.mem 31 < ys.length) (h : ∀ hi : s.mem 30 < xs.length, k ys[s.mem 31] < k xs[s.mem 30]) :
      ∃ t, BEval R (takeItem 31 (right (reg 31))) s 2 t ∧ I p t ∧ Picked k xs ys s t := by
    obtain ⟨val,small,_,_⟩ := sp.readRight p s env hj
    have exec := takeItem_run (r := 31) (Or.inr rfl) small r31.2 sp.two
    refine ⟨_,exec,sp.scratch _ _ _ _ (sp.scratch _ _ _ _ env (by decide) (by decide)) (by decide) (by decide),?_⟩
    constructor <;> simp [NatState.put, val]
    · exact il
    · omega
    · omega
    · exact drop_right hj h
  by_cases hi : s.mem 30 < xs.length
  · have a : (reg 30).eval s.mem < nl.eval s.mem := hl ▸ hi
    by_cases hj : s.mem 31 < ys.length
    · have b : (reg 31).eval s.mem < nr.eval s.mem := hr ▸ hj
      obtain ⟨_,_,vl,kl⟩ := sp.readLeft p s env hi
      obtain ⟨_,_,vr,kr⟩ := sp.readRight p s env hj
      by_cases cmp : k ys[s.mem 31] < k xs[s.mem 30]
      · obtain ⟨t,run,inv,pick⟩ := doR hj (fun _ => cmp)
        exact ⟨5,t,.yes ⟨r30,sl⟩ a (.yes ⟨r31,sr⟩ b (.yes ⟨kr,kl⟩ (by rw [vl,vr]; exact cmp) run)),by decide,inv,pick⟩
      · obtain ⟨t,run,inv,pick⟩ := doL hi (fun _ => by omega)
        exact ⟨5,t,.yes ⟨r30,sl⟩ a (.yes ⟨r31,sr⟩ b (.no ⟨kr,kl⟩ (by rw [vl,vr]; omega) run)),by decide,inv,pick⟩
    · obtain ⟨t,run,inv,pick⟩ := doL hi (fun hj' => (hj hj').elim)
      exact ⟨4,t,.yes ⟨r30,sl⟩ a (.no ⟨r31,sr⟩ (by rw [hr]; exact Nat.le_of_not_gt hj) run),by decide,inv,pick⟩
  · have hj : s.mem 31 < ys.length := by omega
    obtain ⟨t,run,inv,pick⟩ := doR hj (fun hi' => (hi hi').elim)
    exact ⟨3,t,.no ⟨r30,sl⟩ (by rw [hl]; exact Nat.le_of_not_gt hi) run,by decide,inv,pick⟩


private structure MergeInv (I : List ℕ → NatState → Prop) (xs ys : List ℕ) (k : ℕ → ℕ)
    (j : ℕ) (s : NatState) : Prop where
  left_le : s.mem 30 ≤ xs.length
  right_le : s.mem 31 ≤ ys.length
  sum : s.mem 30 + s.mem 31 = j
  index : s.mem 32 = j
  contents : ∃ p, I p s ∧ p.length = j ∧
    stableMerge k xs ys = p ++ stableMerge k (xs.drop (s.mem 30)) (ys.drop (s.mem 31))

theorem mergeRuns_correct {R xs ys k nl nr left right key emit I}
    (sp : MergeSpec R xs ys k nl nr left right key emit I) (s : NatState) (env : I [] s) :
    BRun R (mergeRuns nl nr left right key emit) s (4+8*(xs.length+ys.length))
      (I (stableMerge k xs ys)) := by
  let init := (s.put 30 0).put 31 0
  have room := sp.room
  have z : ∀ s : NatState, (0 : Expr).small R s.mem := fun _ => Nat.zero_lt_of_lt sp.two
  have Iinit : I [] init :=
    sp.scratch _ _ _ _ (sp.scratch _ _ _ _ env (by decide) (by decide)) (by decide) (by decide)
  let pick := pickItem nl nr left right key
  let out := emit (reg 32) (reg 33)
  let loopBody := cmds [pick,out]
  have work := forUp_bounded (r := 32) (N := xs.length+ys.length) (C := 6)
    (lo := 0) (hi := nl+nr) (body := loopBody) (MergeInv I xs ys k) init (by decide) room (z _)
    (fun j st inv => by
      obtain ⟨p,hp,_,_⟩ := inv.contents
      obtain ⟨nlv,nrv,hls,hrs⟩ := sp.lengths p st hp
      refine ⟨by have := inv.left_le; have := inv.right_le; have := inv.sum; omega,inv.index,?_,hls,hrs⟩
      change nl.eval st.mem + nr.eval st.mem = _
      rw [nlv,nrv])
    (by
      have hh := sp.scratch _ _ 32 0 Iinit (by decide) (by decide)
      refine ⟨?_,?_,?_,?_,[],hh,rfl,?_⟩ <;> simp [init,NatState.put,Expr.eval])
    (fun j st inv hj => by
      obtain ⟨p,hp,plen,tail⟩ := inv.contents
      obtain ⟨n,t,hr,hn,et,post⟩ := pickItem_run sp hp inv.left_le inv.right_le (inv.sum ▸ hj)
      have idx := post.index.trans inv.index
      obtain ⟨u,he,eu,same⟩ := sp.append _ t et (idx.trans plen.symm) (by omega) post.member
      have h30 := same 30 (by decide) (by decide)
      have h31 := same 31 (by decide) (by decide)
      have h32 := same 32 (by decide) (by decide)
      refine ⟨n+(1+0),u,.seq hr (.seq he (.skip _)),by omega,h32.trans idx,?_⟩
      have eq30 : (u.put 32 (j+1)).mem 30 = t.mem 30 := by simpa [NatState.put] using h30
      have eq31 : (u.put 32 (j+1)).mem 31 = t.mem 31 := by simpa [NatState.put] using h31
      refine ⟨eq30 ▸ post.left_le,eq31 ▸ post.right_le,?_,natPut_here ..,p ++ [t.mem 33],
        sp.scratch _ _ _ _ eu (by decide) (by decide),by simp [plen],?_⟩
      · rw [eq30,eq31,post.step,inv.sum]
      · rw [eq30,eq31,tail,post.tail]; simp)
  obtain ⟨n,t,hr,hn,post⟩ := work
  obtain ⟨p,hp,_,tail⟩ := post.contents
  have l := post.left_le; have r := post.right_le; have both := post.sum
  have emptyL := List.drop_eq_nil_of_le (as := xs) (by omega : xs.length ≤ t.mem 30)
  have emptyR := List.drop_eq_nil_of_le (as := ys) (by omega : ys.length ≤ t.mem 31)
  have eq : stableMerge k xs ys = p := by simpa [emptyL,emptyR,stableMerge] using tail
  refine ⟨1+(1+(n+0)),t,.seq (.set (z _)) (.seq (.set (z _)) (.seq hr (.skip _))),?_,eq ▸ hp⟩
  change n ≤ 2+(xs.length+ys.length-0)*(6+2) at hn
  omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def Scratch (r : ℕ) := 30 ≤ r ∧ r ≤ 33

/-- All changes outside the four cursors lie in the written part of the destination. -/
structure Written (dst : ℕ → ℕ) (s : NatState) (p : List ℕ) (t : NatState) : Prop where
  input : t.input = s.input
  output : t.output = s.output
  keep : ∀ a, ¬ Scratch a → (∀ j < p.length, a ≠ dst j) → t.mem a = s.mem a
  get : ∀ j (h : j < p.length), t.mem (dst j) = p[j]

theorem Written.reg {dst s p t} (w : Written dst s p t) (far : ∀ j, 64 ≤ dst j)
    {r : ℕ} (hr : r < 30) : t.mem r = s.mem r := by
  apply w.keep
  · simp [Scratch]; omega
  · intro j _; have := far j; omega

theorem Written.put_reg {dst s p t} (w : Written dst s p t) (far : ∀ j, 64 ≤ dst j)
    {r v : ℕ} (hr : Scratch r) : Written dst s p (t.put r v) := by
  refine ⟨w.input,w.output,fun a ha hd => ?_,fun j hj => ?_⟩
  · have ne : a ≠ r := fun eq => ha (eq ▸ hr)
    rw [natPut_other _ _ _ _ ne,w.keep a ha hd]
  · have ne : dst j ≠ r := by have := far j; obtain ⟨_,_⟩ := hr; omega
    rw [natPut_other _ _ _ _ ne]; exact w.get j hj

theorem Written.push {dst s p t} (w : Written dst s p t) (inj : Function.Injective dst)
    (x : ℕ) : Written dst s (p ++ [x]) (t.put (dst p.length) x) := by
  refine ⟨w.input,w.output,fun a ha hd => ?_,fun j hj => ?_⟩
  · rw [natPut_other _ _ _ _ (hd _ (by simp))]
    exact w.keep _ ha (fun i hi => hd i (by simp; omega))
  · by_cases inside : j < p.length
    · have ne : dst j ≠ dst p.length := fun he => (Nat.ne_of_lt inside) (inj he)
      rw [natPut_other _ _ _ _ ne,List.getElem_append_left inside]
      exact w.get j inside
    · have eq : j = p.length := by simp at hj; omega
      subst j; simp

/-- Array form of the stable merge correctness theorem. -/
theorem mergeStore_correct {R : ℕ} {xs ys : List ℕ} {k : ℕ → ℕ} {nl nr : Expr}
    {left right key addrE : Expr → Expr} {dst : ℕ → ℕ} (s : NatState)
    (room : xs.length+ys.length < R) (two : 1 < R)
    (far : ∀ j, 128 ≤ dst j) (inj : Function.Injective dst)
    (items : ∀ x ∈ xs++ys, x < R)
    (lens : ∀ p t, Written dst s p t → nl.eval t.mem = xs.length ∧ nr.eval t.mem = ys.length ∧
        nl.small R t.mem ∧ nr.small R t.mem)
    (rdL : ∀ p t, Written dst s p t → ∀ h : t.mem 30 < xs.length,
      let e := left (reg 30)
      e.eval t.mem = xs[t.mem 30] ∧ e.small R t.mem ∧
      (key e).eval t.mem = k xs[t.mem 30] ∧ (key e).small R t.mem)
    (rdR : ∀ p t, Written dst s p t → ∀ h : t.mem 31 < ys.length,
      let e := right (reg 31)
      e.eval t.mem = ys[t.mem 31] ∧ e.small R t.mem ∧
      (key e).eval t.mem = k ys[t.mem 31] ∧ (key e).small R t.mem)
    (adr : ∀ p t, Written dst s p t → t.mem 32 < xs.length+ys.length →
      (addrE (reg 32)).eval t.mem = dst (t.mem 32) ∧ (addrE (reg 32)).small R t.mem) :
    BRun R (mergeRuns nl nr left right key (fun j v => .store (addrE j) v))
      s (4+8*(xs.length+ys.length)) (Written dst s (stableMerge k xs ys)) := by
  have far' (j) : 64 ≤ dst j := by have := far j; omega
  apply mergeRuns_correct (I := Written dst s)
  · refine ⟨room,two,fun p t r v w lo hi => w.put_reg far' ⟨lo,hi⟩,lens,rdL,rdR,?_⟩
    intro p t w eq inside member
    have ⟨va,sa⟩ := adr p t w (eq ▸ inside)
    rw [eq] at va
    have val : (reg 33).small R t.mem := ⟨Or.inl (by decide),items _ member⟩
    have wr : BEval R (.store (addrE (reg 32)) (reg 33)) t 1
        (t.put (dst p.length) (t.mem 33)) := by
      rw [← va]
      exact .store sa (Or.inr (va ▸ far _)) val
    refine ⟨_,wr,w.push inj _,?_⟩
    intro r _ le
    exact natPut_other _ _ _ _ (by have := far p.length; omega)
  · exact ⟨rfl,rfl,fun _ _ _ => rfl,by simp⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

abbrev keyX (pts : Points) (i : ℕ) := (point pts i).1

def xRun (pts : Points) (w b : ℕ) :=
  (((List.range pts.length).drop (b*w)).take w).mergeSort (fun i j => decide (keyX pts i ≤ keyX pts j))

@[simp] theorem xRun_length (pts : Points) (w b : ℕ) : (xRun pts w b).length = min w (pts.length-b*w) := by
  simp [xRun]

theorem xRun_member {pts : Points} {w b i : ℕ} (hm : i ∈ xRun pts w b) : i < pts.length := by
  have h := List.mem_mergeSort.mp hm
  exact List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem xRun_parent (pts : Points) (w b : ℕ) :
    xRun pts (2*w) b = stableMerge (keyX pts) (xRun pts w (2*b)) (xRun pts w (2*b+1)) := by
  let xs := (List.range pts.length).drop (2*b*w)
  have cut : xs.take (w+w) = xs.take w ++ (xs.drop w).take w := by
    rw [List.take_drop (l := xs) (i := w) (j := w)]
    simpa [List.take_take] using (List.take_append_drop w (xs.take (w+w))).symm
  have b0 : b*(2*w) = 2*b*w := by ring
  have b1 : (2*b+1)*w = 2*b*w+w := by ring
  unfold xRun; rw [b0]
  change (xs.take (2*w)).mergeSort _ = stableMerge _ ((xs.take w).mergeSort _) _
  rw [two_mul,cut,mergeSort_append_keys]
  simp [stableMerge,xs,List.drop_drop,b1]

theorem xRun_full (pts : Points) {w} (h : pts.length ≤ w) :
    xRun pts w 0 = xOrder pts := by
  simp [xRun,xOrder,List.take_of_length_le (l := List.range pts.length) (by simpa using h)]

theorem xRun_unit {pts : Points} {b : ℕ} (h : b < pts.length) : xRun pts 1 b = [b] := by
  have hb : b < (List.range pts.length).length := by simpa using h
  simp [xRun,List.drop_eq_getElem_cons hb]

theorem cap_linear (σ : ℕ) : 8*(σ+1)+128 < cap σ := by
  have hp := Nat.pow_le_pow_right (n := σ+3) (by omega) (by decide : 5 ≤ 8)
  change _ < (σ+3)^8
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5)] : 8*(σ+1)+128 < (σ+3)^5) hp

theorem point_key_bound {pts : Points} {σ i} (hw : BoundedWords (pointWords pts) σ) (hi : i < pts.length) :
    (point pts i).1 ≤ σ ∧ (point pts i).2.1 ≤ σ := by
  have hh := (words_point_le hw).2 _ (List.getElem_mem hi)
  simpa [point,List.getElem?_eq_getElem hi] using And.intro hh.1 hh.2.1

def HoldsRun (pts : Points) (s : NatState) (f w b : ℕ) : Prop :=
  ∀ j (h : j < (xRun pts w b).length), s.mem (addr f 0 0 (b*w+j)) = (xRun pts w b)[j]

structure SortState (pts : Points) (s : NatState) (f w : ℕ) : Prop where
  size : s.mem 4 = pts.length
  field : s.mem 7 = f
  width : s.mem 8 = w
  buffers : f = 7 ∨ f = 8
  positive : 0 < w
  input : s.input = []
  output : s.output = []
  coords : ∀ i < pts.length, s.mem (addr 0 0 0 i) = (point pts i).1 ∧ s.mem (addr 1 0 0 i) = (point pts i).2.1
  runs : ∀ b, HoldsRun pts s f w b

theorem sortState_congr {pts s f w} (h : SortState pts s f w) {t : NatState}
    (regs : ∀ r, r = 4 ∨ r = 7 ∨ r = 8 → t.mem r = s.mem r)
    (inp : t.input = s.input) (out : t.output = s.output)
    (cells : ∀ g, g = 0 ∨ g = 1 ∨ g = f → ∀ i, t.mem (addr g 0 0 i) = s.mem (addr g 0 0 i)) :
    SortState pts t f w := by
  refine ⟨(regs _ (by simp)).trans h.size,(regs _ (by simp)).trans h.field,
    (regs _ (by simp)).trans h.width,h.buffers,h.positive,inp.trans h.input,out.trans h.output,?_,?_⟩
  · intro i hi; rw [cells 0 (by simp),cells 1 (by simp)]; exact h.coords i hi
  · intro b j hj; rw [cells f (by simp)]; exact h.runs b j hj

structure SortPass (pts : Points) (s : NatState) (f w b : ℕ) : Prop extends SortState pts s f w where
  base : s.mem 9 = b*(2*w)
  produced : ∀ a < b, HoldsRun pts s (15-f) (2*w) a

theorem pass_put {pts s f w b} (h : SortPass pts s f w b) {r v : ℕ}
    (lo : 9 < r) (hi : r < 30) : SortPass pts (s.put r v) f w b := by
  have cell (g i) : (s.put r v).mem (addr g 0 0 i) = s.mem (addr g 0 0 i) :=
    natPut_other _ _ _ _ (by have := addr_ge g 0 0 i; omega)
  refine ⟨sortState_congr h.toSortState (fun i he => natPut_other _ _ _ _ (by omega)) rfl rfl
    (fun g _ i => cell g i), (natPut_other _ _ _ _ (by omega)).trans h.base,?_⟩
  intro a ha j hj; rw [cell]; exact h.produced a ha j hj

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev xLeft (i : Expr) := table (reg 7) 0 0 (reg 9+i)
abbrev xRight (i : Expr) := table (reg 7) 0 0 (reg 9+reg 10+i)
abbrev xKey (e : Expr) := table 0 0 0 e
abbrev xAddr (j : Expr) := address (15-reg 7) 0 0 (reg 9+j)
abbrev xMerge := mergeRuns (reg 10) (reg 11) xLeft xRight xKey
  (fun j v => .store (xAddr j) v)
abbrev dest (f base : ℕ) (j : ℕ) := addr (15-f) 0 0 (base+j)

theorem Written.cell {f base s p t} (w : Written (dest f base) s p t) (g i : ℕ)
    (diff : g ≠ 15-f) : t.mem (addr g 0 0 i) = s.mem (addr g 0 0 i) := by
  apply w.keep
  · have := addr_ge g 0 0 i; simp [Scratch]; omega
  · intro j _; simp [dest,addr_eq,diff]

theorem xMerge_correct {pts : Points} {σ f w b : ℕ} {s : NatState}
    (hw : BoundedWords (pointWords pts) σ) (pass : SortPass pts s f w b)
    (inside : b*(2*w) < pts.length)
    (nl : s.mem 10 = (xRun pts w (2*b)).length) (nr : s.mem 11 = (xRun pts w (2*b+1)).length) :
    BRun (cap σ) xMerge s (4+8*(xRun pts (2*w) b).length)
      (Written (dest f (b*(2*w))) s (xRun pts (2*w) b)) := by
  let xs := xRun pts w (2*b)
  let ys := xRun pts w (2*b+1)
  let base := b*(2*w)
  have ab : base = 2*b*w := by dsimp [base]; ring
  have ab' : (2*b+1)*w = base+w := by dsimp [base]; ring
  have par : xRun pts (2*w) b = stableMerge (keyX pts) xs ys := xRun_parent ..
  have len : (xRun pts (2*w) b).length = xs.length+ys.length := by rw [par]; simp [stableMerge]
  have size := (words_point_le hw).1
  have capS := cap_gt_sigma σ; have capC := cap_ge σ
  have room : xs.length+ys.length < cap σ := by rw [← len,xRun_length]; omega
  have fb := pass.buffers
  have keepReg {p t} (h : Written (dest f base) s p t) {r : ℕ} (hr : r < 30) :
      t.mem r = s.mem r := h.reg (fun j => (by decide : 64 ≤ 128).trans (addr_ge (15-f) 0 0 (base+j))) hr
  have eq7 {p t} (h : Written (dest f base) s p t) : t.mem 7 = f :=
    (keepReg h (by decide)).trans pass.field
  have eq9 {p t} (h : Written (dest f base) s p t) : t.mem 9 = base :=
    (keepReg h (by decide)).trans pass.base
  have eq10 {p t} (h : Written (dest f base) s p t) : t.mem 10 = xs.length :=
    (keepReg h (by decide)).trans nl
  have eq11 {p t} (h : Written (dest f base) s p t) : t.mem 11 = ys.length :=
    (keepReg h (by decide)).trans nr
  have sreg {t : NatState} {r : ℕ} (hr : r < 64) (v : t.mem r < cap σ) :
      (reg r).small (cap σ) t.mem := ⟨Or.inl hr,v⟩
  have small7 {p t} (h : Written (dest f base) s p t) := sreg (r := 7) (by decide) (by rw [eq7 h]; omega)
  have small9 {p t} (h : Written (dest f base) s p t) := sreg (r := 9) (by decide) (by rw [eq9 h]; dsimp [base]; omega)
  have small10 {p t} (h : Written (dest f base) s p t) := sreg (r := 10) (by decide) (by rw [eq10 h]; omega)
  have zero {t : NatState} : (0 : Expr).small (cap σ) t.mem := by change 0<cap σ; omega
  have lookup {p t} (h : Written (dest f base) s p t) (bb j : ℕ) (hj : j < (xRun pts w bb).length)
      (pos : Expr) (vpos : pos.eval t.mem = bb*w+j) (spos : pos.small (cap σ) t.mem) :
      let e := table (reg 7) 0 0 pos
      e.eval t.mem = (xRun pts w bb)[j] ∧ e.small (cap σ) t.mem ∧
        (xKey e).eval t.mem = keyX pts (xRun pts w bb)[j] ∧ (xKey e).small (cap σ) t.mem := by
    let x := (xRun pts w bb)[j]
    let e := table (reg 7) 0 0 pos
    have xi := xRun_member (List.getElem_mem hj)
    have xe : e.eval t.mem = x := by
      change t.mem (addr (t.mem 7) 0 0 (pos.eval t.mem)) = x
      rw [eq7 h,vpos,h.cell f _ (by omega)]
      exact pass.runs bb j hj
    have se : e.small (cap σ) t.mem := by
      change (address (reg 7) 0 0 pos).small (cap σ) t.mem ∧ Outside 64 ((address (reg 7) 0 0 pos).eval t.mem) ∧ e.eval t.mem < cap σ
      exact ⟨⟨capC,small7 h,zero,zero,spos⟩,addr_external ..,xe ▸ (xi.trans (size.trans_lt capS))⟩
    have ke : (xKey e).eval t.mem = keyX pts x := by
      change t.mem (addr 0 0 0 (e.eval t.mem)) = _
      rw [xe,h.cell 0 _ (by omega)]; exact (pass.coords _ xi).1
    have sk : (xKey e).small (cap σ) t.mem := by
      change (address 0 0 0 e).small (cap σ) t.mem ∧ Outside 64 ((address 0 0 0 e).eval t.mem) ∧ (xKey e).eval t.mem < cap σ
      exact ⟨⟨capC,zero,zero,zero,se⟩,addr_external ..,ke ▸ ((point_key_bound hw xi).1.trans_lt capS)⟩
    exact ⟨xe,se,ke,sk⟩
  rw [len,par]
  apply mergeStore_correct (xs := xs) (ys := ys)
  · exact room
  · omega
  · intro j; exact addr_ge ..
  · intro i j same; simp [dest,addr_eq] at same; exact same
  · intro x hx; rcases List.mem_append.mp hx with l|r
    · exact (xRun_member l).trans (size.trans_lt capS)
    · exact (xRun_member r).trans (size.trans_lt capS)
  · intro p t h; exact ⟨eq10 h,eq11 h,small10 h,sreg (by decide) (by rw [eq11 h]; omega)⟩
  · intro p t h hj
    apply lookup h (2*b) (t.mem 30) hj (reg 9+reg 30)
    · change t.mem 9+t.mem 30 = _; rw [eq9 h,ab]
    · exact ⟨small9 h,sreg (by decide) (by omega)⟩
  · intro p t h hj
    apply lookup h (2*b+1) (t.mem 31) hj (reg 9+reg 10+reg 31)
    · change t.mem 9+t.mem 10+t.mem 31 = _
      rw [eq9 h,eq10 h,ab']
      have firstFull : xs.length = w := by
        change t.mem 31 < (xRun pts w (2*b+1)).length at hj
        rw [xRun_length,ab'] at hj
        change (xRun pts w (2*b)).length = w
        rw [xRun_length,← ab]; omega
      rw [firstFull]
    · exact ⟨⟨small9 h,small10 h⟩,sreg (by decide) (by omega)⟩
  · intro p t h hj
    refine ⟨?_,capC,⟨by change 15<cap σ; omega,small7 h⟩,zero,zero,small9 h,sreg (by decide) (by omega)⟩
    change addr (15-t.mem 7) 0 0 (t.mem 9+t.mem 32) = _
    rw [eq7 h,eq9 h]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev xNl : Expr := .bin .min (reg 8) (reg 4-reg 9)
abbrev xNr : Expr := .bin .min (reg 8) (reg 4-(reg 9+reg 10))
abbrev sortBlock := cmds [.set 10 xNl,.set 11 xNr,xMerge,.set 9 (reg 9+2*reg 8)]
abbrev sortPassCmd := cmds [.set 9 0,.whileLt (reg 9) (reg 4) sortBlock,
  .set 8 (2*reg 8),.set 7 (15-reg 7)]

theorem evalSet {R r e s v} (h : e.small R s.mem) (eq : e.eval s.mem = v) :
    BEval R (.set r e) s 1 (s.put r v) := eq ▸ Executes.set h

theorem smallReg {R r} {s : NatState} (hr : r < 64) (v : s.mem r < R) :
    (reg r).small R s.mem := ⟨Or.inl hr,v⟩

private theorem nextPass {pts f w b s t} (p : SortPass pts s f w b)
    (wr : Written (dest f (b*(2*w))) s (xRun pts (2*w) b) t) :
    SortPass pts (t.put 9 ((b+1)*(2*w))) f w (b+1) := by
  let base := b*(2*w)
  let u := t.put 9 ((b+1)*(2*w))
  have uc (g i) : u.mem (addr g 0 0 i) = t.mem (addr g 0 0 i) :=
    natPut_other _ _ _ _ (by have := addr_ge g 0 0 i; omega)
  have fval := p.buffers
  have far (j) : 64 ≤ dest f base j := (by decide : 64 ≤ 128).trans (addr_ge ..)
  have state : SortState pts u f w := by
    refine sortState_congr (t := u) p.toSortState ?_ wr.input wr.output ?_
    · intro r hr
      have ne : r ≠ 9 := by omega
      exact (natPut_other _ _ _ _ ne).trans (wr.reg far (by omega))
    · intro g hg i
      rw [uc,wr.cell g i (by omega)]
  refine ⟨state,natPut_here ..,?_⟩
  intro a ha j hj
  rw [uc]
  by_cases eq : a = b
  · subst a; exact wr.get j hj
  · have less : a < b := by omega
    have old := p.produced a less j hj
    have jlt : j < 2*w := by rw [xRun_length] at hj; omega
    have le := Nat.mul_le_mul_right (2*w) (show a+1 ≤ b by omega)
    rw [Nat.add_mul,one_mul] at le
    have before : a*(2*w)+j < b*(2*w) := by omega
    apply Eq.trans _ old
    apply wr.keep
    · have h := addr_ge (15-f) 0 0 (a*(2*w)+j); unfold Scratch; omega
    · intro z _; simp [dest,addr_eq]; omega

theorem sortBlock_run {pts σ f w b s} (hw : BoundedWords (pointWords pts) σ)
    (p : SortPass pts s f w b) (inside : b*(2*w) < pts.length) (width : w < pts.length) :
    BRun (cap σ) sortBlock s (7+8*min (2*w) (pts.length-b*(2*w)))
      (fun t => SortPass pts t f w (b+1)) := by
  let base := b*(2*w)
  let x := min w (pts.length-base)
  let y := min w (pts.length-(base+x))
  let u := s.put 10 x
  let v := u.put 11 y
  have capS := cap_gt_sigma σ; have capC := cap_ge σ; have size := (words_point_le hw).1
  have s4 := p.size; have s8 := p.width; have s9 := p.base
  have s4' := smallReg (s := s) (r := 4) (by decide) (by omega : s.mem 4 < cap σ)
  have s8' := smallReg (s := s) (r := 8) (by decide) (by omega : s.mem 8 < cap σ)
  have s9' := smallReg (s := s) (r := 9) (by decide) (by omega : s.mem 9 < cap σ)
  have set10 : BEval (cap σ) (.set 10 xNl) s 1 u := by
    apply evalSet (e := xNl)
    · exact ⟨s8',s4',s9'⟩
    · change min (s.mem 8) (s.mem 4 - s.mem 9) = x; rw [s8,s4,s9]
  have u4 : u.mem 4 = pts.length := by simpa [u,NatState.put] using s4
  have u8 : u.mem 8 = w := by simpa [u,NatState.put] using s8
  have u9 : u.mem 9 = base := by simpa [u,NatState.put] using s9
  have u10 : u.mem 10 = x := natPut_here ..
  have xle : x ≤ w := min_le_left .. 
  have baseLt : base < pts.length := inside
  have set11 : BEval (cap σ) (.set 11 xNr) u 1 v := by
    apply evalSet (e := xNr)
    · refine ⟨smallReg (by decide) (by omega),smallReg (by decide) (by omega),
        smallReg (by decide) (by omega),smallReg (by decide) (by omega)⟩
    · change min (u.mem 8) (u.mem 4-(u.mem 9+u.mem 10)) = y
      rw [u8,u4,u9,u10]
  have pv : SortPass pts v f w b := pass_put (pass_put p (r := 10) (by decide) (by decide)) (by decide) (by decide)
  have ab : 2*b*w = base := by dsimp [base]; ring
  have rb : (2*b+1)*w = base+w := by dsimp [base]; ring
  have v10 : v.mem 10 = (xRun pts w (2*b)).length := by simp [v,u,x,NatState.put,ab]
  have v11 : v.mem 11 = (xRun pts w (2*b+1)).length := by
    change y = _; simp only [xRun_length,rb]; dsimp [y,x]; omega
  obtain ⟨n,t,hm,hn,wr⟩ := xMerge_correct hw pv inside v10 v11
  have far (j) : 64 ≤ dest f base j := (by decide : 64 ≤ 128).trans (addr_ge ..)
  have t9 := (wr.reg far (by decide : 9 < 30)).trans pv.base
  have t8 := (wr.reg far (by decide : 8 < 30)).trans pv.width
  have inc : BEval (cap σ) (.set 9 (reg 9+2*reg 8)) t 1 (t.put 9 ((b+1)*(2*w))) := by
    apply evalSet
    · exact ⟨smallReg (by decide) (by omega),by change 2<cap σ; omega,smallReg (by decide) (by omega)⟩
    · change t.mem 9+2*t.mem 8 = _; rw [t9,t8]; ring
  refine ⟨1+(1+(n+(1+0))),_,.seq set10 (.seq set11 (.seq hm (.seq inc (.skip _)))),?_,nextPass pv wr⟩
  rw [xRun_length] at hn; omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem sortPass_run {pts σ f w s} (hw : BoundedWords (pointWords pts) σ)
    (start : SortState pts s f w) (width : w < pts.length) :
    BRun (cap σ) sortPassCmd s (4+16*pts.length) (fun t => SortState pts t (15-f) (2*w)) := by
  let I := fun t => ∃ b, SortPass pts t f w b ∧ t.mem 9 ≤ pts.length+2*w
  let pot := fun t : NatState => 1+16*(pts.length-t.mem 9)
  have size := (words_point_le hw).1; have capC := cap_linear σ
  have p0 : SortPass pts (s.put 9 0) f w 0 := by
    refine ⟨sortState_congr (t := s.put 9 0) start ?_ rfl rfl ?_,by simp,by simp⟩
    · intro r hr; exact natPut_other _ _ _ _ (by omega)
    · intro g _ i; exact natPut_other _ _ _ _ (by have := addr_ge g 0 0 i; omega)
  have work := while_bounded (R := cap σ) (a := reg 9) (b := reg 4) (body := sortBlock) I pot
    (fun t h => by
      obtain ⟨b,p,bound⟩ := h; have := p.size
      exact ⟨smallReg (s := t) (r := 9) (by decide) (by omega),smallReg (s := t) (r := 4) (by decide) (by omega)⟩)
    (fun t _ => by dsimp [pot]; omega)
    (fun t h test => by
      obtain ⟨b,p,hb⟩ := h
      have inside : b*(2*w) < pts.length := by simpa [Expr.eval,p.base,p.size] using test
      obtain ⟨n,u,he,hn,pu⟩ := sortBlock_run hw p inside width
      have ub : u.mem 9 = b*(2*w)+2*w := by rw [pu.base,Nat.add_mul,one_mul]
      refine ⟨n,u,he,⟨b+1,pu,by omega⟩,?_⟩
      simp only [pot,p.base,ub]
      have wp := p.positive
      omega)
    _ (show I (s.put 9 0) from ⟨0,p0,by simp⟩)
  obtain ⟨n,t,he,hn,⟨b,p,_⟩,hstop⟩ := work
  have done : pts.length ≤ b*(2*w) := by simpa [Expr.eval,p.size,p.base] using hstop
  let u := t.put 8 (2*w)
  let v := u.put 7 (15-f)
  have fb := p.buffers
  have t8 := p.width
  have wr8 : BEval (cap σ) (.set 8 (2*reg 8)) t 1 u :=
    evalSet ⟨by change 2<cap σ; omega,smallReg (by decide) (by omega)⟩ (congrArg (2*·) t8)
  have u7 : u.mem 7 = f := by simpa [u,NatState.put] using p.field
  have wr7 : BEval (cap σ) (.set 7 (15-reg 7)) u 1 v :=
    evalSet ⟨by change 15<cap σ; omega,smallReg (by decide) (by omega)⟩ (congrArg (15-·) u7)
  have z : (0 : Expr).small (cap σ) s.mem := by change 0<cap σ; omega
  refine ⟨1+(n+(1+(1+0))),v,.seq (.set z) (.seq he (.seq wr8 (.seq wr7 (.skip _)))),?_,?_⟩
  · simp [pot] at hn; omega
  · have cells (g i) : v.mem (addr g 0 0 i) = t.mem (addr g 0 0 i) := by
      have ge := addr_ge g 0 0 i
      rw [show v.mem (addr g 0 0 i) = u.mem (addr g 0 0 i) from natPut_other _ _ _ _ (by omega)]
      exact natPut_other _ _ _ _ (by omega)
    refine ⟨by simpa [v,u,NatState.put] using p.size,natPut_here ..,by simp [v,u,NatState.put],
      by omega,by have := p.positive; omega,p.input,p.output,?_,?_⟩
    · intro i hi; rw [cells,cells]; exact p.coords i hi
    · intro a j hj; rw [cells]
      apply p.produced a _ j hj
      by_contra! h
      have le := Nat.mul_le_mul_right (2*w) h
      rw [xRun_length] at hj; omega

private theorem outer_run {pts σ s f l} (hw : BoundedWords (pointWords pts) σ)
    (start : SortState pts s f (2^l)) (width : 2^l ≤ 2*(pts.length+1)) :
    BRun (cap σ) (.whileLt (reg 8) (reg 4) sortPassCmd) s
      (1+(height pts.length-l)*(5+16*pts.length)) (SortedInput pts) := by
  have size := (words_point_le hw).1; have capC := cap_linear σ
  have s4 := start.size; have s8 := start.width
  have testOK : (reg 8).small (cap σ) s.mem ∧ (reg 4).small (cap σ) s.mem :=
    ⟨smallReg (by decide) (by omega),smallReg (by decide) (by omega)⟩
  by_cases lt : 2^l < pts.length
  · obtain ⟨n,t,he,hn,pt⟩ := sortPass_run hw start lt
    have eq : 2*2^l = 2^(l+1) := by ring
    rw [eq] at pt
    obtain ⟨m,u,rest,hm,sorted⟩ := outer_run (l := l+1) hw pt (by rw [← eq]; omega)
    have less : l < height pts.length :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt.trans_le (le_max_right ..))
    have rem : height pts.length-l = height pts.length-(l+1)+1 := by omega
    refine ⟨1+n+m,u,.more testOK (by change s.mem 8 < s.mem 4; omega) he rest,?_,sorted⟩
    rw [rem,Nat.add_mul,one_mul]; omega
  · refine ⟨1,s,.stop testOK (by change s.mem 4 ≤ s.mem 8; omega),by omega,start.size,
      start.field ▸ start.buffers,start.input,start.output,start.coords,?_⟩
    intro r i hr
    have full := xRun_full pts (le_of_not_gt lt)
    rw [← full] at hr
    have valid := List.getElem?_eq_some_iff.mp hr
    obtain ⟨bound,val⟩ := valid
    simpa [start.field,val] using start.runs 0 r bound
termination_by height pts.length-l
decreasing_by
  have le : l < height pts.length :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt.trans_le (le_max_right ..))
  omega

theorem sort_identifiers_by_x_proof : SortXTrace := by
  refine ⟨20,?_⟩
  intro pts σ hw s input
  obtain ⟨_,hn,_,pending,out,arr⟩ := input
  let u := s.put 7 7
  let v := u.put 8 1
  have cells (f j) : v.mem (addr f 0 0 j) = s.mem (addr f 0 0 j) := by
    have ge := addr_ge f 0 0 j
    rw [show v.mem (addr f 0 0 j) = u.mem (addr f 0 0 j) from natPut_other _ _ _ _ (by omega)]
    exact natPut_other _ _ _ _ (by omega)
  have st : SortState pts v 7 1 := by
    refine ⟨by simpa [v,u,NatState.put] using hn,by simp [v,u,NatState.put],natPut_here ..,
      Or.inl rfl,by decide,by change s.input = []; simpa using pending,out,?_,?_⟩
    · intro i hi; rw [cells,cells]; exact ⟨(arr i hi).1,(arr i hi).2.1⟩
    · intro b j hj; rw [cells]
      have bound : j < min 1 (pts.length-b) := by simpa using hj
      have hb : b < pts.length := by omega
      have eq : j=0 := by omega
      subst j; simpa [xRun_unit hb] using (arr b hb).2.2
  obtain ⟨n,t,he,hcost,post⟩ := outer_run (l := 0) hw st (by simp only [pow_zero]; omega)
  have capC := cap_ge σ
  have s7 : (7 : Expr).small (cap σ) s.mem := by change 7<cap σ; omega
  have u1 : (1 : Expr).small (cap σ) u.mem := by change 1<cap σ; omega
  refine ⟨1+(1+(n+0)),t,.seq (.set s7) (.seq (.set u1) (.seq he (.skip _))),?_,post⟩
  simp only [Nat.sub_zero] at hcost
  unfold H
  nlinarith [Nat.zero_le (height pts.length * pts.length)]

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : SortXTrace := by
  exact sort_identifiers_by_x_proof
