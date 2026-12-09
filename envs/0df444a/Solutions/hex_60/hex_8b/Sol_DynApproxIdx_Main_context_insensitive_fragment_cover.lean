-- Prove2me | solution 1 for DynApproxIdx.Main.context_insensitive_fragment_cover
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:15:52.050165+00:00
-- url     : https://prove2.me/submissions/e5deb955-5829-4777-9fae-1320ab7601e7

import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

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

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih

private theorem edge_words (lv : ℕ) (r : Option FragmentRow) :
    coverSpelling (edgePiece lv r)=fragmentSpelling (rowTokens r) := by
  cases r with
  | none => rfl
  | some p => obtain ⟨x,n⟩ := p; simp [edgePiece,coverSpelling,FragmentPiece.tokens,rowTokens]

private theorem edge_count (lv : ℕ) (r : Option FragmentRow) : (edgePiece lv r).length ≤ 1 := by
  cases r <;> simp [edgePiece]

private theorem leaf_words (lv : ℕ) (s : W) :
    coverSpelling (s.map (fun x => (⟨lv,x,1⟩ : FragmentPiece))) = fragmentSpelling s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simpa [coverSpelling,FragmentPiece.tokens,fragmentSpelling] using congrArg (x.spell++·) ih

private theorem cover_app (p q : List FragmentPiece) :
    coverSpelling (p++q)=coverSpelling p++coverSpelling q := by simp [coverSpelling]

private theorem cover_words (level : ℕ) (s : W) (ops : List FragmentPass) :
    coverSpelling (fragmentCover level s ops)=fragmentSpelling s := by
  induction ops generalizing level s with
  | nil => exact leaf_words level s
  | cons op ops ih =>
    simp only [fragmentCover,cover_app,edge_words,ih,pass_spelling]
    have eq := (cut_spec op s).1
    exact (by simpa [fragmentSpelling] using congrArg fragmentSpelling eq.symm)

private theorem loc_join {lv : ℕ → W} {p q : List FragmentPiece} {a : ℕ}
    (h : CoverLocated lv a p) (j : CoverLocated lv (a+(coverSpelling p).length) q) :
    CoverLocated lv a (p++q) := by
  induction p generalizing a with
  | nil => simpa [coverSpelling] using j
  | cons f fs ih =>
    refine ⟨h.1,ih h.2 ?_⟩
    simpa [coverSpelling,Nat.add_assoc] using j

private theorem edge_loc (lv : ℕ → W) (i : ℕ) (a b : W) (r : Option FragmentRow)
    (h : lv i=a++rowTokens r++b) (pos : ∀ row∈r,0 < row.2) :
    CoverLocated lv (fragmentSpelling a).length (edgePiece i r) := by
  cases r with
  | none => trivial
  | some v =>
    cases v with
    | mk x n => exact ⟨⟨pos (x,n) (by simp),a,b,h,rfl⟩,trivial⟩

private theorem leaf_loc (lv : ℕ → W) (i : ℕ) (a s b : W)
    (h : lv i=a++s++b) :
    CoverLocated lv (fragmentSpelling a).length (s.map (fun x => ⟨i,x,1⟩)) := by
  induction s generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨⟨Nat.zero_lt_succ 0,a,xs++b,by simpa [FragmentPiece.tokens,List.append_assoc] using h,rfl⟩,?_⟩
    have eq : lv i=(a++[x])++xs++b := by simpa [List.append_assoc] using h
    simpa [fragmentSpelling,FragmentPiece.tokens] using ih (a++[x]) eq

private theorem pass_empty (op : FragmentPass) : op.apply []=[] := by cases op <;> rfl

private theorem empty_cover (level : ℕ) (ops : List FragmentPass) : fragmentCover level [] ops=[] := by
  induction ops generalizing level with
  | nil => rfl
  | cons op ops ih =>
    simp [fragmentCover,fragmentCut,clipFragmentEnd,edgePiece,pass_empty,ih]

private theorem positioned (level : ℕ) (s : W) (ops : List FragmentPass) (layer : ℕ → W)
    (a b : W) (path : CompressionPath layer level ops) (base : layer level=a++s++b) :
    CoverLocated layer (fragmentSpelling a).length (fragmentCover level s ops) ∧
    (fragmentCover level s ops).length ≤ 2*ops.length+(layer (level+ops.length)).length := by
  induction ops generalizing level s a b with
  | nil =>
    refine ⟨leaf_loc _ _ _ _ _ base,?_⟩
    simp [fragmentCover,base]
    omega
  | cons op ops ih =>
    let z := fragmentCut op s
    let l := edgePiece level z.left
    let mid := fragmentCover (level+1) (op.apply z.middle) ops
    let r := edgePiece level z.right
    have cat : fragmentCover level s (op::ops)=l++mid++r := rfl
    obtain ⟨parts,lp,rp,inside⟩ := cut_spec op s
    change s=rowTokens z.left++z.middle++rowTokens z.right at parts
    have lwords : coverSpelling l=fragmentSpelling (rowTokens z.left) := edge_words _ _
    have mwords : coverSpelling mid=fragmentSpelling z.middle :=
      (cover_words _ _ _).trans (pass_spelling op z.middle)
    have assembled : layer level=a++(rowTokens z.left++z.middle++rowTokens z.right)++b :=
      base.trans (congrArg (fun word : W => a++word++b) parts)
    have hl : CoverLocated layer (fragmentSpelling a).length l := by
      apply edge_loc _ _ _ (z.middle++rowTokens z.right++b) z.left _ lp
      simpa only [List.append_assoc] using assembled
    have hr : CoverLocated layer (fragmentSpelling (a++rowTokens z.left++z.middle)).length r := by
      apply edge_loc _ _ _ b z.right _ rp
      simpa only [List.append_assoc] using assembled
    have hm : CoverLocated layer ((fragmentSpelling a).length+(coverSpelling l).length) mid ∧
        mid.length ≤ 2*ops.length+(layer (level+1+ops.length)).length := by
      by_cases empty : z.middle=[]
      · simp [mid,empty,pass_empty,empty_cover,CoverLocated]
      · have next : layer (level+1)=op.apply (a++rowTokens z.left)++op.apply z.middle++
            op.apply (rowTokens z.right++b) := by rw [path.1,base,inside a b empty]
        have hr' := ih _ _ _ _ path.2 next
        simpa [lwords,pass_spelling,fragmentSpelling] using hr'
    rw [cat]
    refine ⟨loc_join (loc_join hl hm.1) ?_,?_⟩
    · simpa [cover_app,lwords,mwords,fragmentSpelling,Nat.add_assoc] using hr
    · have hleft : l.length ≤ 1 := edge_count _ _
      have hright : r.length ≤ 1 := edge_count _ _
      have hb := hm.2
      have eq : level + 1 + ops.length = level + (op::ops).length := by simp; omega
      rw [eq] at hb
      simp only [List.length_append,List.length_cons,Nat.mul_succ] at *
      omega

theorem solution (level : ℕ) (s : List ParseSymbol) (ops : List FragmentPass) :
    coverSpelling (fragmentCover level s ops)=fragmentSpelling s ∧
    ∀ (layer : ℕ → List ParseSymbol) (a b : List ParseSymbol),
      CompressionPath layer level ops → layer level = a++s++b →
      CoverLocated layer (fragmentSpelling a).length (fragmentCover level s ops) ∧
      (fragmentCover level s ops).length ≤ 2*ops.length+(layer (level+ops.length)).length :=
  ⟨cover_words _ _ _,positioned _ _ _⟩
