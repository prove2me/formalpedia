-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_fragment_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:24:53.397806+00:00
-- url     : https://prove2.me/submissions/8874c347-5cdb-4f45-be39-2d381e33fa3b

import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit
import Theorems.hex_ca.hex_be.Thm_DynApproxIdx_Main_native_persistent_fragment_endpoint
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Theorems.hex_ac.hex_a1.Thm_DynApproxIdx_Main_indexed_fragment_level
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
open DynApproxIdx.Main IndexedFragmentKeys
private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem stable_half (L : Finset ParseSymbol) (a b : W)
    (h : boundary (halfSafe L) a b) :
    halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => simp [halfLevel]
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have miss := h x (by simp) y (by simp)
      change ¬ (x ∈ L ∧ y ∉ L) at miss
      change halfLevel L (x::y::ys) = x::halfLevel L (y::ys)
      rw [halfLevel,if_neg miss]
  | case3 x y xs hit ih =>
    have rr := ih (shortened (shortened h))
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    conv_rhs => rw [halfLevel,if_pos hit,List.cons_append]
    rw [rr]
  | case4 x y xs miss ih =>
    have rr := ih (shortened h)
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    conv_rhs => rw [halfLevel,if_neg miss,List.cons_append]
    rw [←List.cons_append,rr]


private def passEdge : FragmentPass → ParseSymbol → ParseSymbol → Prop
  | .runs => (· ≠ ·)
  | .half L => halfSafe L

private theorem stable_pass (f : FragmentPass) (a b : W)
    (h : boundary (passEdge f) a b) : f.apply (a++b)=f.apply a++f.apply b := by
  cases f with
  | runs => exact stable_run _ _ h
  | half L => exact stable_half _ _ _ h

private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private def directed (op : FragmentPass) (rev : Bool) (x y : ParseSymbol) : Prop :=
  if rev then passEdge op y x else passEdge op x y

private theorem clip_spec (op : FragmentPass) (rev : Bool) (s : W) :
    let z := clipFragmentEnd op rev s
    s=rowTokens z.1++z.2 ∧ (∀ r∈z.1,0 < r.2) ∧
    ∀ env : W, boundary (directed op rev) (env++rowTokens z.1) z.2 := by
  cases s with
  | nil => simp [clipFragmentEnd,rowTokens,boundary]
  | cons x xs =>
    cases op with
    | runs =>
      obtain ⟨eq,marks⟩ := initial_spec x xs
      simp only [clipFragmentEnd,rowTokens,Option.mem_some_iff,List.replicate_succ,List.cons_append]
      refine ⟨congrArg (x::·) eq,fun _ e => e ▸ Nat.zero_lt_succ _,?_⟩
      intro env a ha b hb
      have ex : x=a := by
        change a∈(env++List.replicate ((takeInitial x xs).1+1) x).getLast? at ha
        simpa [List.getLast?_append,List.getLast?_replicate] using ha
      subst a
      cases rev with
      | false => exact marks b hb
      | true => exact (marks b hb).symm
    | half L =>
      cases rev <;> by_cases real : x∈L
      · simp only [clipFragmentEnd,real,not_true_eq_false,decide_false,Bool.false_eq_true,
          if_false,rowTokens,List.nil_append,Option.not_mem_none,forall_false,implies_true,
          true_and,List.append_nil]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact real (eq.symm ▸ h.1)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact real (eq.symm ▸ h.1)

private theorem row_rev (r : Option FragmentRow) : (rowTokens r).reverse=rowTokens r := by
  cases r with
  | none => rfl
  | some v => cases v; simp [rowTokens]

private theorem cut_spec (op : FragmentPass) (s : W) :
    let z := fragmentCut op s
    s=rowTokens z.left++z.middle++rowTokens z.right ∧
      (∀ r∈z.left, 0 < r.2) ∧ (∀ r∈z.right, 0 < r.2) ∧
      (∀ a b : W, z.middle≠[] →
        op.apply (a++s++b)=op.apply (a++rowTokens z.left)++op.apply z.middle++
          op.apply (rowTokens z.right++b)) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have hl := clip_spec op false s
      have hr := clip_spec op true t.reverse
      simp only [el,er] at hl hr
      have teq : t=m.reverse++rowTokens r := by
        simpa only [List.reverse_reverse,List.reverse_append,row_rev] using congrArg List.reverse hr.1
      have seq : s=rowTokens l++m.reverse++rowTokens r := by rw [hl.1,teq,List.append_assoc]
      simp only [fragmentCut,el,er]
      refine ⟨seq,hl.2.1,hr.2.1,?_⟩
      intro a b keep
      have gl : boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r++b) := by
        have old := hl.2.2 a
        rw [teq] at old
        change boundary (passEdge op) _ _ at old
        cases em : m.reverse with
        | nil => exact False.elim (keep em)
        | cons h n => simpa [boundary,em] using old
      have gr : boundary (passEdge op) m.reverse (rowTokens r++b) := by
        have old := hr.2.2 b.reverse
        intro x hx y hy
        have hy' : y∈(b.reverse++rowTokens r).getLast? := by
          have re : (rowTokens r++b).reverse=b.reverse++rowTokens r := by simp [row_rev]
          rwa [←re,List.getLast?_reverse]
        exact old _ hy' _ (by simpa using hx)
      have e1 := stable_pass op (a++rowTokens l) (m.reverse++rowTokens r++b) gl
      have e2 := stable_pass op m.reverse (rowTokens r++b) gr
      rw [seq]
      simpa [List.append_assoc] using e1.trans (by simpa [List.append_assoc] using congrArg (op.apply (a++rowTokens l)++·) e2)

private theorem apply_empty (op : FragmentPass) (s : W) : op.apply s=[] ↔ s=[] := by
  cases op with
  | runs =>
    cases s with
    | nil => simp [FragmentPass.apply,runLevel,parseRuns]
    | cons x xs =>
      obtain ⟨n,r,en⟩ := rows_cons x xs
      simp [FragmentPass.apply,runLevel,en]
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => simp [FragmentPass.apply,halfLevel]
    | case3 _ _ _ hit _ => simp [FragmentPass.apply,halfLevel,hit]
    | case4 _ _ _ miss _ => simp [FragmentPass.apply,halfLevel,miss]


private theorem initial_cap (x : ParseSymbol) (p q : W) :
    (takeInitial x p).1=min p.length (takeInitial x (p++q)).1 := by
  induction p with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · simp only [takeInitial,if_pos h,List.cons_append,List.length_cons]
      omega
    · simp [takeInitial,h]

private theorem hold_cap (op : FragmentPass) (rev : Bool) (p q : W) :
    fragmentHold op rev p=min p.length (fragmentHold op rev (p++q)) := by
  cases p with
  | nil => simp [fragmentHold,clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs =>
      have eq := initial_cap x xs q
      simp only [fragmentHold,List.cons_append,clipFragmentEnd,rowTokens,List.length_replicate,List.length_cons]
      omega
    | half L => cases rev <;> by_cases mem : x∈L <;>
        simp [fragmentHold,clipFragmentEnd,mem,rowTokens]

private theorem raw_cuts (op : FragmentPass) (a s b : W) :
    let z := fragmentCut op s
    let lo := a.length+fragmentHold op false (s++b)
    let hi := a.length+s.length-fragmentHold op true (a++s).reverse
    (z.middle=[] → hi≤lo) ∧ (z.middle ≠ [] →
       lo=(a++rowTokens z.left).length ∧ hi=(a++rowTokens z.left++z.middle).length) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have lt := (clip_spec op false s).1
      simp only [el] at lt
      have rt := (clip_spec op true t.reverse).1
      simp only [er] at rt
      have al := hold_cap op false s b
      change (rowTokens (clipFragmentEnd op false s).1).length = _ at al
      rw [el] at al
      have ar := hold_cap op true t.reverse ((rowTokens l).reverse++a.reverse)
      change (rowTokens (clipFragmentEnd op true t.reverse).1).length = _ at ar
      rw [er] at ar
      have hrev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
        rw [lt]; simp [List.reverse_append,List.append_assoc]
      rw [←hrev] at ar
      have tl := congrArg List.length lt
      have tr := congrArg List.length rt
      simp only [List.length_append,List.length_reverse] at ar tl tr
      simp only [fragmentCut,el,er,List.length_append,List.length_reverse]
      simp only [] at al ar
      constructor
      · intro emp
        have e0 := congrArg List.length emp
        simp only [List.length_reverse,List.length_nil] at e0
        omega
      · intro ne
        have pos : 0 < m.length := by simpa [List.length_pos_iff] using ne
        constructor <;> omega

private theorem join_run_len (a b : List ParseRunRow) :
    a.length ≤ (closeParseCursor (joinRunEnds a b)).length := by
  cases a with
  | nil => simp
  | cons x xs =>
    cases b with
    | nil => simp [closeParseCursor,joinRunEnds,prependRunRow]
    | cons y ys => by_cases same : x.1=y.1 <;>
        simp [closeParseCursor,joinRunEnds,prependRunRow,same]

private theorem join_half_len (L : Finset ParseSymbol) (x y : Option ParseSymbol) (a b : W) :
    a.length ≤ (closeParseCursor (joinHalfEnds L x y a b)).length := by
  cases a with
  | nil => simp
  | cons p ps =>
    cases b with
    | nil => simp [closeParseCursor,joinHalfEnds]
    | cons q qs =>
      cases x with
      | none => simp [closeParseCursor,joinHalfEnds]
      | some x =>
        cases y with
        | none => simp [closeParseCursor,joinHalfEnds]
        | some y => by_cases hit : x∈L ∧ y∉L <;>
            simp [closeParseCursor,joinHalfEnds,hit]

private theorem append_mono (op : FragmentPass) (p q : W) :
    (op.apply p).length≤(op.apply (p++q)).length := by
  cases op with
  | runs =>
    have h := join_run_len (parseRuns p).reverse (parseRuns q)
    simpa [FragmentPass.apply,runLevel,recompression_boundary_join.1] using h
  | half L =>
    have h := join_half_len L p.getLast? q.head? (halfLevel L p).reverse (halfLevel L q)
    simpa [FragmentPass.apply,recompression_boundary_join.2.1] using h

private theorem prefix_mono (op : FragmentPass) (w : W) {a b : ℕ} (h : a≤b) :
    (op.apply (w.take a)).length ≤ (op.apply (w.take b)).length := by
  have j := append_mono op ((w.take b).take a) ((w.take b).drop a)
  rw [List.take_append_drop] at j
  simpa [List.take_take,Nat.min_eq_left h] using j

private theorem stable_middle (op : FragmentPass) (a s : W) (keep : (fragmentCut op s).middle≠[]) :
    let z := fragmentCut op s
    op.apply ((a++rowTokens z.left)++z.middle)=op.apply (a++rowTokens z.left)++op.apply z.middle := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have old := (clip_spec op false s).2.2 a
      simp only [el] at old
      have hs := (clip_spec op true t.reverse).1
      simp only [er] at hs
      have teq : t=m.reverse++rowTokens r := by
        simpa [row_rev] using congrArg List.reverse hs
      rw [teq] at old
      simp only [fragmentCut,el,er] at keep ⊢
      apply stable_pass
      change boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r) at old
      cases e : m.reverse with
      | nil => exact False.elim (keep e)
      | cons x xs => simpa [e,boundary] using old

private theorem cut_interval (op : FragmentPass) (a s b : W) :
    let whole := a++s++b
    let x := lookupLeftCut op whole a.length
    let y := lookupRightCut op whole (a.length+s.length)
    retainedFragment op s=layerSlice (op.apply whole) x y ∧
      (x<y ↔ retainedFragment op s≠[]) ∧ y≤(op.apply whole).length := by
  let w := a++s++b
  let lo := a.length+fragmentHold op false (s++b)
  let hi := a.length+s.length-fragmentHold op true (a++s).reverse
  let z := fragmentCut op s
  have lb : lookupLeftCut op w a.length=(op.apply (w.take lo)).length := by
    simp [lookupLeftCut,w,lo,List.append_assoc]
  have ub : lookupRightCut op w (a.length+s.length)=(op.apply (w.take hi)).length := by
    have E : w.take (a.length+s.length)=a++s := by
      rw [←List.length_append]; exact List.take_left
    simp only [lookupRightCut,hi,E]
  change _=layerSlice (op.apply w) _ _ ∧ _
  rw [lb,ub]
  have top := append_mono op (w.take hi) (w.drop hi)
  rw [List.take_append_drop] at top
  refine ⟨?_,?_,top⟩
  all_goals
    by_cases gone : z.middle=[]
    · have hraw := (raw_cuts op a s b).1 gone
      have le : (op.apply (w.take hi)).length ≤ (op.apply (w.take lo)).length := prefix_mono op w hraw
      have nil : retainedFragment op s=[] := (apply_empty op _).mpr gone
      first | solve | simp [nil,layerSlice,Nat.sub_eq_zero_of_le le] | simp [nil, Nat.not_lt_of_ge le]
    · obtain ⟨L,R⟩ := (raw_cuts op a s b).2 gone
      change lo=(a++rowTokens z.left).length at L
      change hi=(a++rowTokens z.left++z.middle).length at R
      let A := a++rowTokens z.left
      let C := rowTokens z.right++b
      have form : w=A++z.middle++C := by
        have h := (cut_spec op s).1
        change s=rowTokens z.left++z.middle++rowTokens z.right at h
        simp only [w,A,C,h,List.append_assoc]
      have rawL : w.take lo=A := by
        rw [L,form,List.append_assoc]; exact List.take_left
      have rawR : w.take hi=A++z.middle := by
        rw [R,form]; exact List.take_left
      have pref : op.apply (A++z.middle)=op.apply A++op.apply z.middle := stable_middle _ _ _ gone
      have split : op.apply w=op.apply A++op.apply z.middle++op.apply C := (cut_spec op s).2.2.2 a b gone
      have pos : 0 < (op.apply z.middle).length :=
        List.length_pos_iff.mpr (fun n => gone ((apply_empty op _).mp n))
      rw [rawL,rawR,pref,List.length_append]
      first
        | rw [split,List.append_assoc]; simp [retainedFragment,layerSlice,z]
        | exact ⟨fun _ n => gone ((apply_empty op _).mp n),fun _ => by omega⟩
private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega


private theorem pass_shrinks (op : FragmentPass) (s : W) : (op.apply s).length ≤ s.length := by
  cases op with
  | runs => exact run_len _
  | half L => exact half_len _ _

private theorem at_interval (op : FragmentPass) (w : W) (l r : ℕ) (hl : l≤r) (hr : r≤w.length) :
    let x := lookupLeftCut op w l
    let y := lookupRightCut op w r
    retainedFragment op (layerSlice w l r)=layerSlice (op.apply w) x y ∧
      (x<y ↔ retainedFragment op (layerSlice w l r)≠[]) ∧ y≤(op.apply w).length := by
  let a := w.take l
  let s := layerSlice w l r
  let b := w.drop r
  have la : a.length=l := by simp [a,Nat.min_eq_left (hl.trans hr)]
  have ls : s.length=r-l := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right hr l)]
  have ls' : a.length + s.length=r := by omega
  have form : a++s++b=w := by
    change w.take l++(w.drop l).take (r-l)++w.drop r=w
    rw [←List.take_add,Nat.add_sub_of_le hl,List.take_append_drop]
  have h := cut_interval op a s b
  have e : l+s.length=r := by omega
  simpa only [form,la,e] using h


private theorem cap_row (op : FragmentPass) (rev : Bool) (p q : W) :
    trim p.length (clipFragmentEnd op rev (p++q)).1=(clipFragmentEnd op rev p).1 := by
  cases p with
  | nil => cases h : (clipFragmentEnd op rev q).1 <;> simp [clipFragmentEnd,trim]
  | cons x xs =>
    cases op with
    | runs =>
      have cap := initial_cap x xs q
      simp only [List.cons_append,List.length_cons,clipFragmentEnd,trim]
      have m : min (xs.length+1) ((takeInitial x (xs++q)).1+1)=(takeInitial x xs).1+1 := by omega
      dsimp only [bind,Option.bind];rw [m];rfl
    | half L =>
      cases rev <;> by_cases h : x∈L <;> simp [clipFragmentEnd,trim,h]

private theorem left_right (op : FragmentPass) (a s b : W) :
    let l := trim s.length (clipFragmentEnd op false (s++b)).1
    let r := trim (s.length-arity l) (clipFragmentEnd op true (a++s).reverse).1
    l=(fragmentCut op s).left ∧ r=(fragmentCut op s).right := by
  rw [cap_row]
  cases eq : clipFragmentEnd op false s with
  | mk l t =>
    have sp := (clip_spec op false s).1
    rw [eq] at sp
    have cnt : (rowTokens l).length=arity l := by cases l <;> simp [rowTokens,arity]
    have lens := congrArg List.length sp
    simp only [List.length_append,cnt] at lens
    have rev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
      conv_lhs => rw [sp];simp [List.reverse_append,List.append_assoc]
    simp only [fragmentCut,eq]
    constructor
    · trivial
    · rw [rev,show s.length-arity l=t.reverse.length by simp;omega,cap_row]



open DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint
open DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private abbrev desc := NativeFragmentEndpoint.descriptor
private abbrev mcut := NativeFragmentEndpoint.cut

private def clippedWord (n : ℕ) (v : ℕ×ℕ) : ℕ×ℕ := (min 1 (min n v.2)*v.1, min n v.2)

private theorem clips (n : ℕ) (name : ParseSymbol→ℕ) (v : Option FragmentRow) :
    clippedWord n (nameWord name v)=nameWord name (trim n v) := by
  cases v with
  | none => simp [clippedWord,nameWord,trim]
  | some a =>
    obtain ⟨x,k⟩:=a
    by_cases empty:min n k=0
    · have z : n=0 ∨ k=0:=by omega
      simp [clippedWord,nameWord,trim,empty,z]
    · have z : ¬(n=0 ∨ k=0):=by omega
      have h:min 1 (min n k)=1:=by omega
      simp [clippedWord,nameWord,trim,z,h]

private theorem span (w:W) (op:FragmentPass) (l r:ℕ) (hl:l≤r) (hr:r≤w.length) :
    let s:=layerSlice w l r;let a:=trim (r-l) (desc false op w l)
    let b:=trim (r-l-arity a) (desc true op w r)
    let x:=lookupLeftCut op w l;let y:=lookupRightCut op w r
    a=(fragmentCut op s).left ∧ b=(fragmentCut op s).right ∧
    layerSlice (op.apply w) (min x y) y = retainedFragment op s ∧ y≤(op.apply w).length := by
  intro s a b x y
  let pre := w.take l
  let post := w.drop r
  have lp : pre.length=l := by simp [pre,Nat.min_eq_left (hl.trans hr)]
  have ls : s.length=r-l := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right hr l)]
  have form : pre++s++post=w := by
    change w.take l++(w.drop l).take (r-l)++w.drop r=w
    rw [←List.take_add,Nat.add_sub_of_le hl,List.take_append_drop]
  have suffix : w.drop l=s++post := by conv_lhs => rw [←form,←lp];simp
  have pref : w.take r=pre++s := by
    have n : (pre++s).length=r := by simp [lp,ls];omega
    rw [←form,←n,List.take_left]
  have arms:=left_right op pre s post
  change a=(fragmentCut op s).left ∧ b=(fragmentCut op s).right ∧ _ 
  have left:a=(fragmentCut op s).left:=by simpa only [a,desc,NativeFragmentEndpoint.descriptor,Bool.false_eq_true,if_false,suffix,ls] using arms.1
  have right:b=(fragmentCut op s).right:=by simpa only [b,a,desc,NativeFragmentEndpoint.descriptor,Bool.false_eq_true,if_false,if_true,suffix,pref,ls] using arms.2
  obtain ⟨next,_,endok⟩:=at_interval op w l r hl hr
  refine ⟨left,right,?_,endok⟩
  have norm:layerSlice (op.apply w) (min x y) y=layerSlice (op.apply w) x y:=by
    rcases le_total x y with h|h
    · rw [Nat.min_eq_left h]
    · simp [layerSlice,Nat.min_eq_right h,Nat.sub_eq_zero_of_le h]
  exact norm.trans next.symm

private theorem namesBound {R i} {xs:W} {name:ParseSymbol→ℕ} (op:FragmentPass) (rev:Bool)
    (xsSmall:xs.length<R) (names:∀x∈xs,name x+1<R) :
    let d:=nameWord name (desc rev op xs i)
    d.1<R ∧ d.2<R ∧ mcut rev op xs i<R:=by
  intro d
  let v:=if rev then (xs.take i).reverse else xs.drop i
  have cap:v.length≤xs.length:=by cases rev <;>simp [v]
  have members:∀x∈v,x∈xs:=by
    intro x h;cases rev
    · exact List.mem_of_mem_drop h
    · have hh:x∈(xs.take i).reverse:=h
      exact List.mem_of_mem_take (List.mem_reverse.mp hh)
  have out:desc rev op xs i=(clipFragmentEnd op rev v).1:=by cases rev <;>rfl
  have bound:mcut rev op xs i<R:=by
    cases rev <;>change (op.apply (xs.take _)).length<R <;>exact (pass_shrinks ..).trans_lt ((List.take_sublist ..).length_le.trans_lt xsSmall)
  have b:0<R:=by omega
  change (nameWord name (desc rev op xs i)).1<R ∧ (nameWord name (desc rev op xs i)).2<R ∧ mcut rev op xs i<R;rw [out]
  cases h:(clipFragmentEnd op rev v).1 with
  | none=>exact ⟨b,b,bound⟩
  | some a=>
    obtain ⟨x,k⟩:=a
    have opn:=clip_spec op rev v
    have eq:v=List.replicate k x++(clipFragmentEnd op rev v).2:=by simpa only [h,rowTokens] using opn.1
    have hk:0<k:=opn.2.1 (x,k) h
    have mem:x∈v:=by rw [eq];exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    have len:=congrArg List.length eq
    simp only [List.length_append,List.length_replicate] at len
    exact ⟨names _ (members _ mem),by change k<R;omega,bound⟩

private abbrev Plan := List (ℕ×Expr×ℕ)
private def committed : Plan → NatState → NatState
  | [],s=>s
  | (r,_,v)::ps,s=>committed ps (s.put r v)
private def accepted (R:ℕ) : Plan → NatState → Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ accepted R ps (s.put r v)
private def cmdPlan (a:Plan) := assigns (a.map (fun v=>(v.1,v.2.1)))
private theorem planEval {R} (a:Plan) (s:NatState) (ok:accepted R a s) :
    BEval R (cmdPlan a) s a.length (committed a s) := by
  induction a generalizing s with
  | nil=>exact .skip _
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨eq,b,next⟩:=ok
    have fst:BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set b
    change BEval R (.seq (.set r e) (cmdPlan t)) s (t.length+1) (committed t (s.put r x))
    rw [Nat.add_comm];exact Executes.seq fst (ih _ next)
private theorem planFrame (a:Plan) (s:NatState) : let u:=committed a s
    u.input=s.input ∧ u.output=s.output ∧ ∀j,(∀k∈a,j≠k.1) → u.mem j=s.mem j:=by
  induction a generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨ip,ot,keep⟩:=ih (s.put r x)
    refine ⟨ip,ot,?_⟩;intro j nj
    apply (keep j (fun k h=>nj _ (by simp [h]))).trans
    have diff:j≠r:=nj (r,e,x) (List.mem_cons_self ..)
    simp [NatState.put,Function.update_of_ne diff]

private def saveL (l r:ℕ) (v:ℕ×ℕ) (x:ℕ) : Plan :=
  let z:=clippedWord (r-l) v
  [(51,emin (reg 50-reg 45) (reg 48),z.2),(52,trimName 51,z.1),(53,reg 49,x),
   (54,reg 45,l),(45,reg 50,r)]
private def saveR (l r a:ℕ) (v:ℕ×ℕ) (x y:ℕ) : Plan :=
  let z:=clippedWord (r-l-a) v
  [(55,emin (reg 50-reg 54-reg 51) (reg 48),z.2),(56,trimName 55,z.1),
   (57,emin (reg 53) (reg 49),min x y),(58,reg 49,y)]

private theorem leftPlan {R l r a b x} (s:NatState) (h1:1<R) (bl:l<R) (br:r<R) (ba:a<R) (bb:b<R) (bx:x<R)
    (lo:s.mem 45=l) (hi:s.mem 50=r) (name:s.mem 47=a) (amount:s.mem 48=b) (parent:s.mem 49=x) :
    accepted R (saveL l r (a,b) x) s := by
  have m:min (r-l) b<R:=lt_of_le_of_lt (Nat.min_le_right ..) bb
  have minus:Expr.eval s.mem (reg 50-reg 45)=r-l:=by change s.mem 50-s.mem 45=r-l;rw [hi,lo]
  have small:(reg 50-reg 45).small R s.mem:=⟨⟨Or.inl (by decide),hi ▸ br⟩,⟨Or.inl (by decide),lo ▸ bl⟩⟩
  simp [minus,small,saveL,accepted,clippedWord,trimName,emin,Expr.eval,Expr.small,Op.nat,Outside,NatState.put,
    lo,hi,name,amount,parent,bl,br,ba,bb,bx,h1,m]

private theorem rightPlan {R l r a id n x y} (s:NatState) (h1:1<R) (bl:l<R) (br:r<R) (ba:a<R) (bi:id<R) (bn:n<R) (bx:x<R) (byy:y<R)
    (lo:s.mem 54=l) (hi:s.mem 50=r) (la:s.mem 51=a) (name:s.mem 47=id) (amount:s.mem 48=n)
    (left:s.mem 53=x) (parent:s.mem 49=y) : accepted R (saveR l r a (id,n) x y) s := by
  have m:min (r-l-a) n<R:=lt_of_le_of_lt (Nat.min_le_right ..) bn
  have minus:Expr.eval s.mem (reg 50-reg 54-reg 51)=r-l-a:=by change s.mem 50-s.mem 54-s.mem 51=r-l-a;rw [hi,lo,la]
  have small:(reg 50-reg 54-reg 51).small R s.mem:=⟨⟨⟨Or.inl (by decide),hi ▸ br⟩,⟨Or.inl (by decide),lo ▸ bl⟩⟩,⟨Or.inl (by decide),la ▸ ba⟩⟩
  simp [minus,small,saveR,accepted,clippedWord,trimName,emin,Expr.eval,Expr.small,Op.nat,Outside,NatState.put,
    name,amount,parent,left,bi,bn,bx,byy,h1,m]

private theorem leftWords (s:NatState) (l r:ℕ) (v:ℕ×ℕ) (x:ℕ) :
    let d:=committed (saveL l r v x) s
    d.mem 45=r ∧ d.mem 54=l ∧ (d.mem 52,d.mem 51)=clippedWord (r-l) v ∧ d.mem 53=x := by
  simp [saveL,committed,NatState.put]
private theorem rightWords (s:NatState) (l r a:ℕ) (v:ℕ×ℕ) (x y:ℕ) :
    let d:=committed (saveR l r a v x y) s
    (d.mem 56,d.mem 55)=clippedWord (r-l-a) v ∧ d.mem 57=min x y ∧ d.mem 58=y := by
  simp [saveR,committed,NatState.put]


private structure Frame (q : ℕ) (s d : NatState) : Prop where
  inp : d.input=s.input
  out : d.output=s.output
  atCell : ∀j,j∉NativeFragmentSplit.scratch → (j<q+10 ∨ q+19 ≤ j) → d.mem j=s.mem j

private theorem Frame.refl {q s} : Frame q s s := ⟨rfl,rfl,fun _ _ _=>rfl⟩

private theorem Frame.trans {q s u d} (a : Frame q s u) (b : Frame q u d) : Frame q s d :=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rng=>(b.atCell j nr rng).trans (a.atCell j nr rng)⟩

private theorem Frame.put {q} (s : NatState) {r : ℕ} (allowed : r∈NativeFragmentSplit.scratch) (v : ℕ) : Frame q s (s.put r v) := by
  refine ⟨rfl,rfl,?_⟩;intro j nj _;have diff : j≠r := fun eq=>nj (eq ▸ allowed)
  simp [NatState.put,Function.update_of_ne diff]

private theorem Frame.heap {q s d} (f : Frame q s d) (j : ℕ) (lo : 128 ≤ j) (hi : j<q) : d.mem j=s.mem j := by
  exact f.atCell _ (by simp [NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega) (Or.inl (by omega))

private theorem Frame.saved {q s d} (f : Frame q s d) (lo : 128 ≤ q) {i : ℕ} (small : i<64) (nr : i∉NativeFragmentSplit.scratch) : d.mem i=s.mem i :=
  f.atCell i nr (Or.inl (by omega))

private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : Frame q s d) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f.heap _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f.heap (p+5) (by omega) (by omega)];exact ia h1
    · rw [f.heap (p+6) (by omega) (by omega)];exact ib h2


private theorem planChanges {q} (a:Plan) (s:NatState) (keys:∀k∈a,k.1∈NativeFragmentSplit.scratch) :
    Frame q s (committed a s) := by
  obtain ⟨ip,ot,keep⟩:=planFrame a s
  exact ⟨ip,ot,fun j nj _=>keep j (fun k inc eq=>nj (eq ▸ keys k inc))⟩

private theorem fromSmall {q} (s d:NatState) (ip:d.input=s.input) (ot:d.output=s.output)
    (keep:∀j,j∉NativeFragmentEndpoint.scratch → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j) : Frame q s d :=
  ⟨ip,ot,fun j nj rg=>keep j (fun hj=>nj (Finset.mem_union_left _ hj)) rg⟩

private theorem repBudget {R C q p decode name op t} {s:NatState} (ok:0<R)
  (atR:Frontier R C q op decode name s.mem p t) : Budget R name (words decode t) := by
  cases t with
  | none=>exact ⟨ok,ok,fun _ h=>False.elim (List.not_mem_nil h),fun _ h=>False.elim (List.not_mem_nil h)⟩
  | some t=>exact atR.2

private theorem repTransport {R C q p decode name op t} {s d:NatState}
    (atR:Frontier R C q op decode name s.mem p t) (f:Frame q s d) : Frontier R C q op decode name d.mem p t:=by
  cases t with
  | none=>trivial
  | some t=>exact ⟨treeFrame _ atR.1 f,atR.2⟩

theorem solution : NativeFragmentSplit.Specification := by
  constructor
  · intro op R C q p l r decode name t s xs raw split x y qlow cap hl hr c0 q0 p0 lo hi len rep
    let a:=desc false op xs l;let b:=desc true op xs r
    let A:=nameWord name a;let B:=nameWord name b
    let L:=clippedWord (r-l) A;let M:=clippedWord (r-l-L.2) B
    have bd:=repBudget (by omega:0<R) rep
    have fit:xs.length<R:=bd.count
    have one:1<R:=by omega
    obtain ⟨a1,a2,xb⟩:=namesBound (i:=l) op false fit bd.names
    obtain ⟨b1,b2,yb⟩:=namesBound (i:=r) op true fit bd.names
    change A.1<R at a1;change A.2<R at a2;change x<R at xb
    change B.1<R at b1;change B.2<R at b2;change y<R at yb
    have ll:L.2<R:=lt_of_le_of_lt (Nat.min_le_right ..) a2
    have ep:=native_persistent_fragment_endpoint.1.1
    obtain ⟨n,u,nt,runL,uid,un,ux,ui,uo,uk⟩:=ep op false R C q p l decode name t s qlow cap (hl.trans hr) c0 q0 p0 lo len rep
    change u.mem 47=A.1 at uid;change u.mem 48=A.2 at un;change u.mem 49=x at ux
    have uh (i:ℕ) (ni:i∉NativeFragmentEndpoint.scratch) (si:i<64) := uk i ni (Or.inl (by omega))
    have validL:=leftPlan u one (by omega:l<R) (by omega:r<R) a1 a2 xb ((uh 45 (by decide) (by decide)).trans lo)
      ((uh 50 (by decide) (by decide)).trans hi) uid un ux
    let v:=committed (saveL l r A x) u
    have rL:BEval R saveLeft u 5 v:=planEval _ _ validL
    obtain ⟨vl,vl0,vL,vx⟩:=leftWords u l r A x
    change v.mem 45=r at vl;change v.mem 54=l at vl0;change (v.mem 52,v.mem 51)=L at vL;change v.mem 53=x at vx
    have lf:Frame q u v:=planChanges (saveL l r A x) _ (by intro k h;simp [saveL] at h;rcases h with rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
    have vf:Frame q s v:=(fromSmall s u ui uo uk).trans lf
    obtain ⟨m,z,mt,runR,zid,zn,zy,zi,zo,zk⟩:=ep op true R C q p r decode name t v qlow cap hr
      ((vf.saved qlow (by decide) (by decide)).trans c0)
      ((vf.saved qlow (by decide) (by decide)).trans q0)
      ((vf.saved qlow (by decide) (by decide)).trans p0) vl
      ((vf.saved qlow (by decide) (by decide)).trans len) (repTransport rep vf)
    change z.mem 47=B.1 at zid;change z.mem 48=B.2 at zn;change z.mem 49=y at zy
    have zh (i:ℕ) (ni:i∉NativeFragmentEndpoint.scratch) (si:i<64) := zk i ni (Or.inl (by omega))
    have zh0 : z.mem 50=r:=(zh 50 (by decide) (by decide)).trans ((vf.saved qlow (by decide) (by decide)).trans hi)
    have zA:(z.mem 52,z.mem 51)=L:=by rw [zh 52 (by decide) (by decide),zh 51 (by decide) (by decide)];exact vL
    have readyR:=rightPlan z one (by omega:l<R) (by omega:r<R) ll b1 b2 xb yb
      ((zh 54 (by decide) (by decide)).trans vl0) zh0 (congrArg Prod.snd zA) zid zn
      ((zh 53 (by decide) (by decide)).trans vx) zy
    let d:=committed (saveR l r L.2 B x y) z
    have rR:BEval R saveRight z 4 d:=planEval _ _ readyR
    obtain ⟨dM,dx,dy⟩:=rightWords z l r L.2 B x y
    change (d.mem 56,d.mem 55)=M at dM;change d.mem 57=min x y at dx;change d.mem 58=y at dy
    have df:Frame q z d:=planChanges (saveR l r L.2 B x y) _ (by intro k h;simp [saveR] at h;rcases h with rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
    have frame:Frame q s d:=(vf.trans (fromSmall v z zi zo zk)).trans df
    obtain ⟨ca,cb,inside,pop⟩:=span xs op l r hl hr
    have left:L=nameWord name split.left:=(clips (r-l) name a).trans (congrArg (nameWord name) ca)
    have count: L.2=arity (trim (r-l) a):=by
      have e:=congrArg Prod.snd (clips (r-l) name a);cases h:trim (r-l) a <;>simp [h,nameWord,arity] at * <;>exact e
    have right:M=nameWord name split.right:=by
      change clippedWord (r-l-L.2) (nameWord name b)=_
      rw [count,clips];exact congrArg (nameWord name) cb
    have dA:(d.mem 52,d.mem 51)=L:=by
      have same:= (planFrame (saveR l r L.2 B x y) z).2.2
      have one: d.mem 52=z.mem 52:=same 52 (by intro k h;simp [saveR] at h;rcases h with rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
      have two: d.mem 51=z.mem 51:=same 51 (by intro k h;simp [saveR] at h;rcases h with rfl|rfl|rfl|rfl <;>dsimp only <;>decide)
      rwa [one,two]
    refine ⟨n+(5+(m+4)),d,by omega,Executes.seq runL (.seq rL (.seq runR rR)),dA.trans left,dM.trans right,
      dx,dy,by rw [dx,dy];exact Nat.min_le_right ..,by rw [dy];exact pop,by rw [dx,dy];exact inside,frame.inp,frame.out,frame.atCell⟩
  · intro mode
    have ep:=native_persistent_fragment_endpoint.1.2
    dsimp only [NativeFragmentSplit.program,Cmd.room,saveLeft,saveRight,assigns,emin,trimName,Expr.need]
    (repeat' first | exact ep _ _ | apply And.intro) <;>decide
