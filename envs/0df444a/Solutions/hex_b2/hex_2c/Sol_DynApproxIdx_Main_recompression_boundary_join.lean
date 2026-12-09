-- Prove2me | solution 1 for DynApproxIdx.Main.recompression_boundary_join
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:10:14.357072+00:00
-- url     : https://prove2.me/submissions/d6efed42-d91b-40ae-bde6-1a4f39bd2659

import Definitions.hex_c7.hex_8e.Def_DynApproxIdx_Main_ParseBoundaryJoin

open DynApproxIdx.Main DynBrooks

private abbrev W := List ParseSymbol
private abbrev Rows := List ParseRunRow

private def linearJoin : Rows → Rows → Rows
  | [],r => r
  | [a],r => prependRunRow a r
  | a::b::s,r => a::linearJoin (b::s) r

private theorem join_end (ls : Rows) (a : ParseRunRow) (r : Rows) :
    linearJoin (ls++[a]) r = ls++prependRunRow a r := by
  induction ls with
  | nil => rfl
  | cons h t ih =>
    cases t with
    | nil => rfl
    | cons h' t =>
      exact congrArg (h::·) ih

private theorem join_zip (ls r : Rows) :
    closeParseCursor (joinRunEnds ls r) = linearJoin ls.reverse r := by
  cases ls with
  | nil => rfl
  | cons a t => simp [closeParseCursor,joinRunEnds,join_end]

private theorem prefix_row (x : ParseSymbol) (l r : Rows) :
    linearJoin (prependRunRow (x,1) l) r =
      prependRunRow (x,1) (linearJoin l r) := by
  cases l with
  | nil => rfl
  | cons a ls =>
    obtain ⟨y,n⟩ := a
    cases ls with
    | nil =>
      cases r with
      | nil =>
        by_cases xy : x=y <;> simp [prependRunRow,linearJoin,xy]
      | cons b rs =>
        obtain ⟨z,m⟩ := b
        by_cases xy : x=y <;> by_cases yz : y=z <;>
          simp_all [prependRunRow,linearJoin,Nat.add_assoc]
    | cons b t =>
      by_cases xy : x=y <;> simp [prependRunRow,linearJoin,xy]

private theorem parse_cons (x : ParseSymbol) (s : W) :
    parseRuns (x::s) = prependRunRow (x,1) (parseRuns s) := by
  cases eq : parseRuns s with
  | nil => simp [parseRuns,eq,prependRunRow]
  | cons b t => obtain ⟨y,n⟩ := b; simp [parseRuns,eq,prependRunRow,Nat.add_comm]

private theorem run_join (p s : W) :
    closeParseCursor (joinRunEnds (parseRuns p).reverse (parseRuns s)) = parseRuns (p++s) := by
  rw [join_zip,List.reverse_reverse]
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [parse_cons,List.cons_append,parse_cons,prefix_row,ih]

private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem half_append (L : Finset ParseSymbol) (a b : W)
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

private theorem left_boundary (L : Finset ParseSymbol) (x : ParseSymbol)
    (hx : x∈L) (p s : W) : boundary (halfSafe L) p (x::s) := by
  intro _ _ b hb h
  have eq : x=b := by simpa using hb
  exact h.2 (eq ▸ hx)

private theorem right_head (L : Finset ParseSymbol) (y : ParseSymbol) (hy : y∉L) (s : W) :
    halfLevel L (y::s) = y::halfLevel L s := by
  cases s with
  | nil => rfl
  | cons z zs =>
    have miss : ¬(y∈L ∧ z∉L) := fun h => hy h.1
    rw [halfLevel,if_neg miss]

private theorem unchanged_zip (side : Finset ParseSymbol) (u v : ParseSymbol)
    (h : ¬(u∈side ∧ v∉side)) (p s : W) :
    joinHalfEnds side (some u) (some v) p s=(p,s) := by
  cases p <;> cases s <;> simp [joinHalfEnds,h]

private theorem half_join (L : Finset ParseSymbol) (p s : W) :
    closeParseCursor (joinHalfEnds L p.getLast? s.head? (halfLevel L p).reverse
        (halfLevel L s)) = halfLevel L (p++s) := by
  cases s with
  | nil =>
    have empty (q : W) : joinHalfEnds L p.getLast? none q []=(q,[]) := by cases q <;> rfl
    change closeParseCursor (joinHalfEnds L p.getLast? none (halfLevel L p).reverse []) = _
    rw [empty]
    simp [closeParseCursor]
  | cons y ys =>
    cases eq : p.reverse with
    | nil =>
      have ep : p=[] := by simpa using congrArg List.reverse eq
      subst p
      simp [halfLevel,closeParseCursor,joinHalfEnds]
    | cons x xs =>
      have split : p=xs.reverse++[x] := by simpa using congrArg List.reverse eq
      rw [split]
      simp only [List.getLast?_append,List.getLast?_singleton,Option.or,List.head?_cons]
      by_cases hit : x∈L ∧ y∉L
      · have tail := half_append L xs.reverse [x] (left_boundary L x hit.1 _ [])
        have front := half_append L xs.reverse (x::y::ys) (left_boundary L x hit.1 _ _)
        rw [tail,right_head L y hit.2 ys,List.append_assoc,List.singleton_append,front]
        change _ = _ ++ halfLevel L (x::y::ys)
        conv_rhs => rw [halfLevel,if_pos hit]
        simp [halfLevel,joinHalfEnds,hit,closeParseCursor]
      · rw [unchanged_zip _ _ _ hit]
        simp only [closeParseCursor,List.reverse_reverse]
        apply (half_append _ _ _ _).symm
        intro a ha b hb
        have xa : x=a := by simpa [List.getLast?_append] using ha
        have yb : y=b := by simpa using hb
        exact xa ▸ yb ▸ hit

private theorem run_succ {w : ℕ} (R : Program) (ω : ℕ → BitVec w) (c : Config w) (n : ℕ) :
    run R ω c (n+1)=step R ω (run R ω c n) := Function.iterate_succ_apply' _ _ _

private theorem native_fusion : RunFusionKernelSpec := by
  intro R e block w ω c _ hpc
  let diff := c.mem 0 - c.mem 1
  let nbit := diff / diff
  let flag := 1 - nbit
  let delta := flag * c.mem 2
  let c1 := c.assign 4 diff
  let c2 := c1.assign 4 nbit
  let c3 := c2.assign 5 1
  let c4 := c3.assign 4 flag
  let c5 := c4.assign 5 delta
  let c6 := c5.assign 3 (c.mem 3+delta)
  have f0 : R[e]?=some (.sub 4 0 1) := block 0 (by decide)
  have f1 : R[e+1]?=some (.udiv 4 4 4) := block 1 (by decide)
  have f2 : R[e+2]?=some (.one 5) := block 2 (by decide)
  have f3 : R[e+3]?=some (.sub 4 5 4) := block 3 (by decide)
  have f4 : R[e+4]?=some (.mul 5 4 2) := block 4 (by decide)
  have f5 : R[e+5]?=some (.add 3 3 5) := block 5 (by decide)
  have p1 : c1.pc=e+1 := by rw [←hpc]; rfl
  have p2 : c2.pc=e+2 := by rw [←hpc]; rfl
  have p3 : c3.pc=e+3 := by rw [←hpc]; rfl
  have p4 : c4.pc=e+4 := by rw [←hpc]; rfl
  have p5 : c5.pc=e+5 := by rw [←hpc]; rfl
  have p6 : c6.pc=e+6 := by rw [←hpc]; rfl
  have r0 : run R ω c 0=c := rfl
  have r1 : run R ω c 1=c1 := by rw [run_succ,r0,step,hpc,f0]
  have r2 : run R ω c 2=c2 := by rw [run_succ,r1,step,p1,f1]; rfl
  have r3 : run R ω c 3=c3 := by rw [run_succ,r2,step,p2,f2]
  have r4 : run R ω c 4=c4 := by rw [run_succ,r3,step,p3,f3]; rfl
  have r5 : run R ω c 5=c5 := by rw [run_succ,r4,step,p4,f4]; rfl
  have r6 : run R ω c 6=c6 := by rw [run_succ,r5,step,p5,f5]; rfl
  have eqFlag : flag = (if c.mem 0=c.mem 1 then 1 else 0) := by
    change (1 - diff / diff) = _
    rw [BitVec.udiv_self]
    by_cases h : c.mem 0 = c.mem 1
    · simp [diff,h]
    · have hdiff : diff≠0#w := sub_ne_zero.mpr h
      have hn : ¬(diff==0#w)=true := fun q => hdiff (beq_iff_eq.mp q)
      rw [if_neg hn,if_neg h]
      exact sub_self _
  change (run R ω c 6).pc=e+6 ∧ _
  rw [r6]
  refine ⟨p6,?_,?_,?_,?_,?_⟩
  · exact eqFlag
  · change c.mem 3+delta=_
    rw [show delta=flag*c.mem 2 from rfl,eqFlag]
    by_cases h : c.mem 0=c.mem 1 <;> simp [h,add_comm]
  · intro same fits
    change (c.mem 3+delta).toNat=_
    rw [show delta=flag*c.mem 2 from rfl,eqFlag,if_pos same,one_mul,add_comm]
    exact Nat.mod_eq_of_lt fits
  · intro t ht
    interval_cases t <;>
      simp only [r0,r1,r2,r3,r4,r5,IsCompleted,hpc,p1,p2,p3,p4,p5,f0,f1,f2,f3,f4,f5]
      <;> simp
  · intro t ht
    interval_cases t <;>
      simp only [r0,r1,r2,r3,r4,r5,r6] <;>
      refine ⟨by first | exact hpc | exact p1 | exact p2 | exact p3 | exact p4 | exact p5 | exact p6,
        by first | rfl | trivial,by first | rfl | trivial,by first | rfl | trivial,?_⟩ <;>
      intro i h3 h4 h5 <;>
      simp [c1,c2,c3,c4,c5,c6,Config.assign,Function.update_of_ne,h3,h4,h5]

theorem solution :
    (∀ p s : List ParseSymbol,
      closeParseCursor (joinRunEnds (parseRuns p).reverse (parseRuns s)) = parseRuns (p++s)) ∧
    (∀ (side : Finset ParseSymbol) (p s : List ParseSymbol),
      closeParseCursor (joinHalfEnds side p.getLast? s.head? (halfLevel side p).reverse
        (halfLevel side s)) = halfLevel side (p++s)) ∧
    RunFusionKernelSpec :=
  ⟨run_join,half_join,native_fusion⟩
