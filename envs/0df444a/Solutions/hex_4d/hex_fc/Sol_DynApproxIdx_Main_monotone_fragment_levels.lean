-- Prove2me | solution 1 for DynApproxIdx.Main.monotone_fragment_levels
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:30:10.041333+00:00
-- url     : https://prove2.me/submissions/6e9e817b-0617-45db-8529-ed4ca0a434bb

import Definitions.hex_44.hex_ca.Def_DynApproxIdx_Main_FragmentLevel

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


private theorem take_next (x y : ParseSymbol) (s : W) :
    (takeInitial x (y::s)).2=if x=y then (takeInitial x s).2 else y::s := by
  by_cases eq : x=y <;> simp [takeInitial,eq]

private theorem take_stop (x : ParseSymbol) (p q : W) (hn : p≠[]) (edge : boundary (· ≠ ·) p q) :
    (takeInitial x (p++q)).2=(takeInitial x p).2++q := by
  induction p with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil =>
      cases q with
      | nil => simp
      | cons z zs =>
        have yz : y≠z := edge _ (by simp) _ (by simp)
        by_cases xy : x=y
        · subst y; simp [takeInitial,yz]
        · simp [takeInitial,xy]
    | cons z zs =>
      rw [List.cons_append,take_next,take_next x y (z::zs)]
      by_cases xy : x=y
      · simpa only [if_pos xy] using ih (by simp) (shortened edge)
      · simp [xy]

private theorem half_extend (L : Finset ParseSymbol) (rev : Bool) (p q : W) (ne : p≠[]) :
    (clipFragmentEnd (.half L) rev (p++q)).2=(clipFragmentEnd (.half L) rev p).2++q := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    cases rev <;> by_cases e : x∈L <;> simp [clipFragmentEnd,e]

private theorem clip_stop (op : FragmentPass) (rev : Bool) (p q : W) (ne : p≠[])
    (edge : boundary (directed op rev) p q) :
    (clipFragmentEnd op rev (p++q)).2=(clipFragmentEnd op rev p).2++q := by
  cases op with
  | half L => exact half_extend _ _ _ _ ne
  | runs =>
    have dir : boundary (· ≠ ·) p q := by
      intro x hx y hy
      cases rev with
      | false => exact edge _ hx _ hy
      | true => exact (edge _ hx _ hy).symm
    cases p with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        cases q with
        | nil => rfl
        | cons z zs =>
          have xz : x≠z := dir _ (by simp) _ (by simp)
          simp [clipFragmentEnd,takeInitial,xz]
      | cons y ys => exact take_stop x (y::ys) _ (by simp) (shortened dir)

private theorem clip_nested (op : FragmentPass) (rev : Bool) (a s b : W)
    (keep : (clipFragmentEnd op rev s).2≠[]) :
    ∃ t : W, (clipFragmentEnd op rev (a++s++b)).2=t++(clipFragmentEnd op rev s).2++b ∧
      a++rowTokens (clipFragmentEnd op rev s).1 =
      rowTokens (clipFragmentEnd op rev (a++s++b)).1++t := by
  let l := rowTokens (clipFragmentEnd op rev s).1
  let u := (clipFragmentEnd op rev s).2
  let clipped := clipFragmentEnd op rev (a++s++b)
  have localFacts := clip_spec op rev s
  change s=l++u ∧ _ at localFacts
  have globalFacts := (clip_spec op rev (a++s++b)).1
  change a++s++b=rowTokens clipped.1++clipped.2 at globalFacts
  have ext : ∃ rest : W, clipped.2=rest++u++b := by
    by_cases non : a++l≠[]
    · have barrier : boundary (directed op rev) (a++l) (u++b) := by
        have h := localFacts.2.2 a
        change boundary (directed op rev) (a++l) u at h
        cases e : u with
        | nil => exact False.elim (keep e)
        | cons x xs => simpa [boundary,e] using h
      have cq := clip_stop op rev (a++l) (u++b) non barrier
      have eq : a++s++b=(a++l)++(u++b) := by rw [localFacts.1]; simp [List.append_assoc]
      exact ⟨_,by change (clipFragmentEnd op rev (a++s++b)).2=_;rw [eq,cq,List.append_assoc]⟩
    · have both := List.append_eq_nil_iff.mp (by simpa using non : a++l=[])
      have src : s≠[] := by intro e; subst s; exact keep rfl
      cases op with
      | runs =>
        cases s with
        | nil => contradiction
        | cons x xs =>
          have lx := both.2
          simp [l,clipFragmentEnd,rowTokens] at lx
      | half L =>
        refine ⟨[],?_⟩
        have eq := half_extend L rev s b src
        simpa [clipped,u,both.1] using eq
  obtain ⟨t,tEq⟩ := ext
  refine ⟨t,tEq,?_⟩
  apply List.append_cancel_right (bs := u++b)
  calc
    (a++l)++(u++b) = a++s++b := by rw [localFacts.1]; simp [List.append_assoc]
    _ = rowTokens clipped.1++clipped.2 := globalFacts
    _ = (rowTokens clipped.1++t)++(u++b) := by rw [tEq]; simp [List.append_assoc]

private theorem trim_caps (op : FragmentPass) (a s b : W)
    (ne : (fragmentCut op s).middle≠[]) :
    ∃ p q : W, (fragmentCut op (a++s++b)).middle=p++(fragmentCut op s).middle++q ∧
      a++rowTokens (fragmentCut op s).left=rowTokens (fragmentCut op (a++s++b)).left++p ∧
      rowTokens (fragmentCut op s).right++b=q++rowTokens (fragmentCut op (a++s++b)).right := by
  let small := clipFragmentEnd op false s
  let large := clipFragmentEnd op false (a++s++b)
  have sn : small.2≠[] := by
    intro e
    apply ne
    change (clipFragmentEnd op true small.2.reverse).2.reverse=[]
    simp [e,clipFragmentEnd]
  obtain ⟨p,eq,edge⟩ := clip_nested op false a s b sn
  change large.2=p++small.2++b at eq
  have mn : (clipFragmentEnd op true small.2.reverse).2≠[] := by
    intro e
    apply ne
    change (clipFragmentEnd op true small.2.reverse).2.reverse=[]
    rw [e]; rfl
  obtain ⟨q,body,tail⟩ := clip_nested op true b.reverse small.2.reverse p.reverse mn
  have revEq : large.2.reverse=b.reverse++small.2.reverse++p.reverse := by simp [eq,List.append_assoc]
  rw [←revEq] at body tail
  refine ⟨p,q.reverse,?_,edge,?_⟩
  · simpa only [fragmentCut,large,small,List.reverse_append,List.reverse_reverse,List.append_assoc] using congrArg List.reverse body
  · simpa only [fragmentCut,List.reverse_append,List.reverse_reverse,row_rev] using congrArg List.reverse tail

private theorem suffix_boundary {op : FragmentPass} {large p mid tail : W}
    (h : boundary (passEdge op) (large++p) (mid++tail)) (keep : mid≠[]) :
    boundary (passEdge op) p mid := by
  cases p with
  | nil => simp [boundary]
  | cons x xs =>
    cases mid with
    | nil => contradiction
    | cons y ys => simpa [boundary,List.getLast?_append] using h

private theorem prefix_boundary {op : FragmentPass} {large q mid before : W}
    (h : boundary (passEdge op) (before++mid) (q++large)) (keep : mid≠[]) :
    boundary (passEdge op) mid q := by
  cases mid with
  | nil => contradiction
  | cons x xs =>
    cases q with
    | nil => simp [boundary]
    | cons y ys => simpa [boundary,List.getLast?_append] using h

private theorem retained_nested (op : FragmentPass) (a s b : W) :
    ∃ p q : W, retainedFragment op (a++s++b)=p++retainedFragment op s++q := by
  let u := fragmentCut op s
  let v := fragmentCut op (a++s++b)
  by_cases empty : u.middle=[]
  · have nil : op.apply u.middle=[] := by rw [empty]; cases op <;> rfl
    exact ⟨retainedFragment op (a++s++b),[],by simp [retainedFragment,show op.apply (fragmentCut op s).middle=[] from nil]⟩
  obtain ⟨p,q,body,eqL,eqR⟩ := trim_caps op a s b empty
  change v.middle=p++u.middle++q at body
  change a++rowTokens u.left=rowTokens v.left++p at eqL
  change rowTokens u.right++b=q++rowTokens v.right at eqR
  let first := clipFragmentEnd op false s
  let last := clipFragmentEnd op true first.2.reverse
  have r1 := clip_spec op true first.2.reverse
  have revShape : first.2=u.middle++rowTokens u.right := by
    simpa only [u,fragmentCut,first,List.reverse_reverse,List.reverse_append,row_rev] using congrArg List.reverse r1.1
  have leftSafe := (clip_spec op false s).2.2 a
  change boundary (passEdge op) (a++rowTokens u.left) first.2 at leftSafe
  rw [eqL,revShape] at leftSafe
  have innerLeft := suffix_boundary leftSafe empty
  have innerRight : boundary (passEdge op) u.middle q := by
    have rr := r1.2.2 b.reverse
    have converted : boundary (passEdge op) u.middle (rowTokens u.right++b) := by
      intro x hx y hy
      have re : (rowTokens u.right++b).reverse=b.reverse++rowTokens u.right := by simp [row_rev]
      have hy' : y∈(b.reverse++rowTokens u.right).getLast? := by rwa [←re,List.getLast?_reverse]
      apply rr y hy' x
      change x∈last.2.reverse.getLast? at hx
      simpa only [List.getLast?_reverse] using hx
    rw [eqR] at converted
    exact prefix_boundary (before := []) (by simpa using converted) empty
  have ex : boundary (passEdge op) p (u.middle++q) := by
    cases e : u.middle with
    | nil => exact False.elim (empty e)
    | cons x xs => simpa [boundary,e] using innerLeft
  refine ⟨op.apply p,op.apply q,?_⟩
  change op.apply v.middle=op.apply p++op.apply u.middle++op.apply q
  rw [body,List.append_assoc,stable_pass _ _ _ ex,stable_pass _ _ _ innerRight,List.append_assoc]

private theorem monotone_level (s a b : W) (ops : List FragmentPass) :
    fragmentLevel s ops ≤ fragmentLevel (a++s++b) ops := by
  induction ops generalizing s a b with
  | nil => rfl
  | cons op ops ih =>
    by_cases small : retainedFragment op s=[]
    · simp [fragmentLevel,small]
    · obtain ⟨p,q,eq⟩ := retained_nested op a s b
      have large : retainedFragment op (a++s++b)≠[] := by
        intro nil
        rw [eq] at nil
        exact small (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp nil).1).2
      have sub := ih (retainedFragment op s) p q
      rw [←eq] at sub
      calc
        fragmentLevel s (op::ops) = 1+fragmentLevel (retainedFragment op s) ops := if_neg small
        _ ≤ 1+fragmentLevel (retainedFragment op (a++s++b)) ops := Nat.add_le_add_left sub 1
        _ = fragmentLevel (a++s++b) (op::ops) := (if_neg large).symm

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

private theorem empty_cover (level : ℕ) (ops : List FragmentPass) : fragmentCover level [] ops=[] := by
  induction ops generalizing level with
  | nil => rfl
  | cons op ops ih =>
    have pass_nil := (apply_empty op []).mpr rfl
    simp [fragmentCover,fragmentCut,clipFragmentEnd,edgePiece,pass_nil,ih]

private theorem edge_level (lv : ℕ) (r : Option FragmentRow) (p : FragmentPiece)
    (h : p∈edgePiece lv r) : p.level=lv := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem edge_witness (lv : ℕ) (r : Option FragmentRow) (h : rowTokens r≠[]) :
    ∃ p∈edgePiece lv r, p.level=lv := by
  cases r with
  | none => exact False.elim (h rfl)
  | some z => exact ⟨⟨lv,z.1,z.2⟩,by simp [edgePiece],rfl⟩

private theorem actual_level (s : W) (ops : List FragmentPass) (lv : ℕ) :
    (∀ p∈fragmentCover lv s ops, p.level ≤ lv+fragmentLevel s ops) ∧
    (s≠[] → ∃ p∈fragmentCover lv s ops, p.level=lv+fragmentLevel s ops) := by
  induction ops generalizing lv s with
  | nil =>
    constructor
    · intro p h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · intro non
      obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil non
      exact ⟨⟨lv,x,1⟩,by simp [fragmentCover],rfl⟩
  | cons op ops ih =>
    let z := fragmentCut op s
    let retained := retainedFragment op s
    let l := edgePiece lv z.left
    let r := edgePiece lv z.right
    have form : fragmentCover lv s (op::ops)=l++fragmentCover (lv+1) retained ops++r := rfl
    rw [form]
    by_cases gone : retained=[]
    · have hlev : fragmentLevel s (op::ops)=0 := if_pos gone
      rw [hlev,gone,empty_cover,List.append_nil,Nat.add_zero]
      constructor
      · intro p hp
        rcases List.mem_append.mp hp with hf | hb
        · exact (edge_level _ _ _ hf).le
        · exact (edge_level _ _ _ hb).le
      · intro non
        have noMid : z.middle=[] := (apply_empty op _).mp gone
        have eq := (cut_spec op s).1
        change s=rowTokens z.left++z.middle++rowTokens z.right at eq
        rw [noMid,List.append_nil] at eq
        by_cases noL : rowTokens z.left=[]
        · have hasR : rowTokens z.right≠[] := by intro nil; apply non; simp [eq,noL,nil]
          obtain ⟨p,hp,atLv⟩ := edge_witness lv _ hasR
          exact ⟨p,List.mem_append_right l hp,atLv⟩
        · obtain ⟨p,hp,atLv⟩ := edge_witness lv _ noL
          exact ⟨p,List.mem_append_left r hp,atLv⟩
    · have hlev : fragmentLevel s (op::ops)=1+fragmentLevel retained ops := if_neg gone
      rw [hlev]
      obtain ⟨limit,witness⟩ := ih retained (lv+1)
      constructor
      · intro p hp
        simp only [List.mem_append] at hp
        rcases hp with (hf | hm) | hb
        · have e := edge_level _ _ _ hf
          omega
        · have e := limit p hm
          omega
        · have e := edge_level _ _ _ hb
          omega
      · intro _
        obtain ⟨p,hp,eq⟩ := witness gone
        exact ⟨p,List.mem_append_left r (List.mem_append_right l hp),by omega⟩

theorem solution (s p q : List ParseSymbol) (ops : List FragmentPass) :
    fragmentLevel s ops ≤ fragmentLevel (p++s++q) ops ∧
    ∀ base : ℕ,
      (∀ a∈fragmentCover base s ops, a.level ≤ base+fragmentLevel s ops) ∧
      (s≠[] → ∃ a∈fragmentCover base s ops, a.level=base+fragmentLevel s ops) :=
  ⟨monotone_level _ _ _ _,actual_level _ _⟩
