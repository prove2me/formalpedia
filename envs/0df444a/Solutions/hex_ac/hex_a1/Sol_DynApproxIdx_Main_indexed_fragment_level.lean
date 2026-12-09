-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_fragment_level
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:10:36.079169+00:00
-- url     : https://prove2.me/submissions/ca233002-538c-49f5-be42-addd8e69e6d2

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join

open DynApproxIdx.Main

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

private theorem read_index (w : W) (ops : List FragmentPass) (l r : ℕ)
    (hl : l ≤ r) (hr : r ≤ w.length) :
    indexedFragmentLevel (makeFragmentOracleIndex w ops) l r = fragmentLevel (layerSlice w l r) ops := by
  induction ops generalizing w l r with
  | nil => rfl
  | cons op ops ih =>
    let x := lookupLeftCut op w l
    let y := lookupRightCut op w r
    have lx : l<w.length+1 := by omega
    have ry : r<w.length+1 := by omega
    have lo : ((makeFragmentOracleRow op w).lower[l]?).getD 0=x := by
      simp [makeFragmentOracleRow,lx,x]
    have hi : ((makeFragmentOracleRow op w).upper[r]?).getD 0=y := by
      simp [makeFragmentOracleRow,ry,y]
    obtain ⟨eq,hit,bound⟩ := at_interval op w l r hl hr
    change _ = layerSlice _ x y at eq
    change x<y ↔ _ at hit
    simp only [makeFragmentOracleIndex,indexedFragmentLevel,lo,hi,fragmentLevel]
    by_cases h : x<y
    · rw [if_pos h,if_neg (hit.mp h),eq,ih _ _ _ h.le bound]
    · have nil : retainedFragment op (layerSlice w l r)=[] := by simpa using hit.not.mp h
      rw [if_neg h,if_pos nil]

private theorem space_bound (w : W) (ops : List FragmentPass) :
    ((makeFragmentOracleIndex w ops).map (fun row => row.lower.size+row.upper.size)).sum ≤
      2*(w.length+1)*ops.length := by
  induction ops generalizing w with
  | nil => simp [makeFragmentOracleIndex]
  | cons op ops ih =>
    have limit : 2*((op.apply w).length+1)*ops.length ≤ 2*(w.length+1)*ops.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (pass_shrinks op w) _))
    have sub := ih (op.apply w)
    simp only [makeFragmentOracleIndex,List.map_cons,List.sum_cons,makeFragmentOracleRow,Array.size_ofFn,
      List.length_cons]
    rw [Nat.mul_succ]
    omega

private def groupCount (op : FragmentPass) (prev : Option ParseSymbol) : W → ℕ
  | [] => 0
  | x::xs => fragmentChildStep op prev x+groupCount op (some x) xs

private theorem right_new (L : Finset ParseSymbol) (x : ParseSymbol) (h : x∉L) (s : W) :
    groupCount (.half L) (some x) s=groupCount (.half L) none s := by
  cases s <;> simp [groupCount,fragmentChildStep,h]

private theorem count_correct (op : FragmentPass) (s : W) :
    (op.apply s).length=groupCount op none s := by
  cases op with
  | runs =>
    change (runLevel s).length=_
    simp only [runLevel,List.length_map]
    induction s with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [rows_length,ih]
        by_cases e : x=y <;> simp [groupCount,fragmentChildStep,e,Ne.symm, Nat.add_comm]
  | half L =>
    change (halfLevel L s).length=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,hit,right_new L y hit.2,Nat.add_comm]
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,miss,Nat.add_comm]

private theorem prefix_scan_at (op : FragmentPass) (prev : Option ParseSymbol) (n i : ℕ) (s : W)
    (h : i≤ s.length) :
    (fragmentPrefixScan op prev n s)[i]?=some (n+groupCount op prev (s.take i)) := by
  induction s generalizing prev n i with
  | nil =>
    have : i=0 := by simpa using h
    subst i; rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i≤xs.length := by simpa using h
      simpa [fragmentPrefixScan,groupCount,Nat.add_assoc] using ih (some x) (n+fragmentChildStep op prev x) i hi

private theorem hold_head (op : FragmentPass) (rev : Bool) (s : W) :
    (fragmentHoldScan op rev s).headD 0=fragmentHold op rev s := by
  induction s with
  | nil => cases op <;> rfl
  | cons x xs ih =>
    cases op with
    | runs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        by_cases e : x=y
        · subst y
          simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,takeInitial] at ih ⊢
          exact ih
        · simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,takeInitial,e,Ne.symm]
    | half L =>
      cases rev <;> by_cases mem : x∈L <;>
        simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,mem]

private theorem hold_scan_at (op : FragmentPass) (rev : Bool) (s : W) (i : ℕ) (h : i≤ s.length) :
    (fragmentHoldScan op rev s)[i]?=some (fragmentHold op rev (s.drop i)) := by
  induction s generalizing i with
  | nil =>
    have : i=0 := by simpa using h
    subst i; rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      have eq := hold_head op rev (x::xs)
      change _=some (fragmentHold op rev (x::xs))
      rw [←eq]; simp [fragmentHoldScan]
    | succ i =>
      have hi : i≤xs.length := by simpa using h
      simpa [fragmentHoldScan] using ih i hi

private theorem hold_le (op : FragmentPass) (rev : Bool) (s : W) : fragmentHold op rev s≤ s.length := by
  have j := congrArg List.length (clip_spec op rev s).1
  change (rowTokens _).length ≤ _
  simp only [List.length_append] at j
  omega

private theorem fast_build (op : FragmentPass) (s : W) : scanFragmentOracleRow op s=makeFragmentOracleRow op s := by
  let P := (fragmentPrefixScan op none 0 s).toArray
  let L := (fragmentHoldScan op false s).toArray
  let R := (fragmentHoldScan op true s.reverse).toArray
  have pc (i : ℕ) (hi : i≤ s.length) : (P[i]?).getD 0=(op.apply (s.take i)).length := by
    have h := prefix_scan_at op none 0 i s hi
    simp [P,h,count_correct]
  have lc (i : ℕ) (hi : i≤ s.length) : (L[i]?).getD 0=fragmentHold op false (s.drop i) := by
    have h := hold_scan_at op false s i hi
    simpa [L] using congrArg (fun q => q.getD 0) h
  have rc (i : ℕ) (hi : i≤ s.length) : (R[s.length-i]?).getD 0=fragmentHold op true (s.take i).reverse := by
    have b : s.length-i≤ s.reverse.length := by simp
    have h := hold_scan_at op true s.reverse (s.length-i) b
    simpa [R,List.drop_reverse,Nat.sub_sub_self hi] using congrArg (fun q => q.getD 0) h
  dsimp only [scanFragmentOracleRow,makeFragmentOracleRow]
  rw [FragmentOracleRow.mk.injEq]
  constructor
  · apply congrArg Array.ofFn
    funext i
    change (P[i.val+(L[i.val]?).getD 0]?).getD 0=_
    have bound := Nat.le_of_lt_succ i.isLt
    rw [lc _ bound,pc]
    · rfl
    · have h := hold_le op false (s.drop i.val)
      simp only [List.length_drop] at h; omega
  · apply congrArg Array.ofFn
    funext i
    change (P[i.val-(R[s.length-i.val]?).getD 0]?).getD 0=_
    have bound := Nat.le_of_lt_succ i.isLt
    rw [rc _ bound,pc]
    · rfl
    · omega

theorem solution (w : List ParseSymbol) (ops : List FragmentPass) :
    (∀ l r : ℕ, l≤r → r≤w.length →
      indexedFragmentLevel (makeFragmentOracleIndex w ops) l r = fragmentLevel (layerSlice w l r) ops) ∧
    ((makeFragmentOracleIndex w ops).map (fun row => row.lower.size+row.upper.size)).sum ≤
      2*(w.length+1)*ops.length ∧
    ∀ op : FragmentPass, scanFragmentOracleRow op w=makeFragmentOracleRow op w :=
  ⟨read_index w ops,space_bound w ops,fun op => fast_build op w⟩
