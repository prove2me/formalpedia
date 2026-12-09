-- Prove2me | solution 1 for DynApproxIdx.Main.persistent_substring_edge_index
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:27:29.164687+00:00
-- url     : https://prove2.me/submissions/d78c3364-e5cd-4a90-b22c-e476ea8e35f3

import Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_0d.hex_24.Thm_DynApproxIdx_Main_indexed_two_fringe_substring
import Theorems.hex_e2.hex_ca.Thm_DynApproxIdx_Main_indexed_anchor_edge_rows
open DynApproxIdx.Main DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.IndexedAnchorRows
open DynApproxIdx.Main.SubstringFringeView DynApproxIdx.Main.SubstringAnchorIndex DynApproxIdx.Main.IndexedFragmentKeys
open DynApproxIdx.Main.ClippedAnchor
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
private theorem oriented_pair (o : Ops α β) (r : Bool) (a b : Tree α β) :
    oriented r (pairAt o r a b)=oriented r a++oriented r b := by cases r <;> simp [oriented,pairAt,pair,Tree.contents]
private theorem oriented_triple (o : Ops α β) (r : Bool) (a b c : Tree α β) :
    oriented r (tripleAt o r a b c)=oriented r a++oriented r b++oriented r c := by cases r <;> simp [oriented,tripleAt,triple,Tree.contents,List.append_assoc]
private theorem valid_pair (r : Bool) {h : ℕ} {a b : Tree α β} (x : Good o h a) (y : Good o h b) :
    Good o (h+1) (pairAt o r a b) := by cases r <;> first | exact .two x y | exact .two y x
private theorem valid_triple (r : Bool) {h : ℕ} {a b c : Tree α β} (x : Good o h a) (y : Good o h b) (z : Good o h c) :
    Good o (h+1) (tripleAt o r a b c) := by cases r <;> first | exact .three x y z | exact .three z y x

set_option linter.unusedSimpArgs false in
private theorem spine_ok (r : Bool) (gap height : ℕ) {t s : Tree α β}
    (ht : Good o (height+gap) t) (hs : Good o height s) :
    (spine o r gap t s).good o (height+gap) ∧ (spine o r gap t s).contents r=oriented r t++oriented r s := by
  induction gap generalizing t with
  | zero => exact ⟨⟨ht,hs⟩,rfl⟩
  | succ f ih =>
    cases ht with
    | two ha hb =>
      rename_i a b
      cases r
      · obtain ⟨g,e⟩ := ih hb
        cases eq : spine o false f b s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair false ha g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_pair true hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hb g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
    | three ha hb hc =>
      rename_i a b c
      cases r
      · obtain ⟨g,e⟩ := ih hc
        cases eq : spine o false f c s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple false ha hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair false ha hb) (valid_pair false g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨valid_triple true hc hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_true,ite_false,Pack.good,Pack.contents,oriented_pair,oriented_triple]
          refine ⟨And.intro (valid_pair true hc hb) (valid_pair true g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
private theorem finish_ok (rev : Bool) (h : ℕ) (k : Pack α β) (g : k.good o h) :
    (∃ h', Good o h' (finish o rev k)) ∧ oriented rev (finish o rev k)=k.contents rev := by
  cases k with
  | one x => exact ⟨⟨h,g⟩,rfl⟩
  | two a b => exact ⟨⟨_,valid_pair rev g.1 g.2⟩,oriented_pair ..⟩
private theorem join_ok {a b : Tree α β} (ha : Good o a.height a) (hb : Good o b.height b) :
    Good o (join o a b).height (join o a b) ∧ (join o a b).contents=a.contents++b.contents := by
  unfold join
  split
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok false (a.height-b.height) b.height (by rwa [show b.height+(a.height-b.height)=a.height by omega]) hb
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok false _ _ g
    exact ⟨(cache v).1.symm ▸ v,f.trans e⟩
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok true (b.height-a.height) a.height (by rwa [show a.height+(b.height-a.height)=b.height by omega]) ha
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok true _ _ g
    have eq := congrArg List.reverse (f.trans e)
    exact ⟨(cache v).1.symm ▸ v,by simpa [oriented] using eq⟩
private theorem some_ok {h : ℕ} {a : Tree α β} (v : Good o h a) : Sound o (some a) := by
  intro t ht;rcases Option.mem_some_iff.mp ht with rfl;exact (cache v).1.symm ▸ v
private theorem no_tree : Sound o (none : Seq α β) := by simp [Sound]
private theorem cat_ok (a b : Seq α β) (ha : Sound o a) (hb : Sound o b) :
    Sound o (cat o a b) ∧ flatten (cat o a b)=flatten a++flatten b := by
  cases a with
  | none => exact ⟨hb,rfl⟩
  | some a =>
    cases b with
    | none => exact ⟨ha,by simp [cat,flatten]⟩
    | some b =>
      obtain ⟨g,e⟩ := join_ok (ha a rfl) (hb b rfl)
      exact ⟨some_ok g,by simp [cat,flatten,e]⟩
private theorem balance (t : RowSeq) (ok : Sound operations t) (N : ℕ) (cap : (flatten t).length ≤ N) :
    height t ≤ Nat.clog 2 (N+1) := by
  cases t with
  | none => simp [height]
  | some t =>
    have data:=cache (ok t rfl)
    simp [flatten] at cap
    change t.height≤_
    by_contra! h
    have grow:=Nat.pow_lt_pow_right (by decide : 1<2) h
    have covered:=Nat.le_pow_clog (by decide : 1<2) (N+1)
    omega

private theorem join_charge (a b : RowSeq) : joinCost a b ≤ max (height a) (height b)+1 := by
  cases a <;> cases b <;> simp [joinCost,height]
  omega

private theorem divide_cost (t : RowSeq) (i : ℕ) (ok : Sound operations t) :
    let part:=divide operations t i
    Sound operations part.1 ∧ Sound operations part.2 ∧ flatten part.1=(flatten t).take i ∧
    flatten part.2=(flatten t).drop i ∧ readSplit t i≤4*(height t+1)^2 := by
  cases t with
  | none => simp [divide,Sound,flatten,readSplit,height]
  | some t =>
    have spec:=measured_sequence_splice NumericRow ℕ operations weight (fun x => by simp [weight,operations])
      (fun a b => by simp [weight,operations])
    simpa [divide,flatten,readSplit,height] using (spec.2 t.height t (ok t rfl)).2.2.2.2.2 i

private theorem attach_ok (right : Bool) (t : RowSeq) (xs : List NumericRow) (ok : Sound operations t)
    (N : ℕ) (space : (flatten t).length+xs.length≤N) :
    let v:=attach right t xs
    Sound operations v.1 ∧ flatten v.1=(if right then flatten t++xs.reverse else xs++flatten t) ∧
    v.2≤xs.length*(Nat.clog 2 (N+1)+1) := by
  induction xs with
  | nil => simp [attach,ok]
  | cons x xs ih =>
    let z:=attach right t xs
    have less : (flatten t).length+xs.length≤N := by simpa using Nat.le_trans (by omega : (flatten t).length+xs.length≤(flatten t).length+(xs.length+1)) space
    obtain ⟨sound,rows,ch⟩:=ih less
    change Sound operations z.1 at sound
    change flatten z.1=_ at rows
    change z.2≤_ at ch
    have sub : (flatten z.1).length≤N := by rw [rows];split <;> simp [List.length_append] <;> omega
    let singleton:=some (tip operations x)
    have gs : Sound operations singleton := some_ok (.leaf x)
    have hz:=balance z.1 sound N sub
    have hl : height singleton=0 := rfl
    cases right
    · obtain ⟨g,f⟩ := cat_ok singleton z.1 gs sound
      have j:=join_charge singleton z.1
      change Sound operations (cat operations singleton z.1) ∧ flatten (cat operations singleton z.1)=(x::xs)++flatten t ∧
        z.2+joinCost singleton z.1≤(xs.length+1)*(Nat.clog 2 (N+1)+1)
      refine ⟨g,by rw [f,rows];rfl,?_⟩
      rw [hl,Nat.zero_max] at j
      rw [Nat.add_mul,one_mul];omega
    · obtain ⟨g,f⟩ := cat_ok z.1 singleton sound gs
      have j:=join_charge z.1 singleton
      change Sound operations (cat operations z.1 singleton) ∧ flatten (cat operations z.1 singleton)=flatten t++(x::xs).reverse ∧
        z.2+joinCost z.1 singleton≤(xs.length+1)*(Nat.clog 2 (N+1)+1)
      refine ⟨g,by rw [f,rows];simp [singleton,flatten,tip,Tree.contents,List.append_assoc],?_⟩
      rw [hl,Nat.max_zero] at j
      rw [Nat.add_mul,one_mul];omega

private theorem subrows_ok (t : RowSeq) (first stop : ℕ) (ok : Sound operations t) :
    let v:=subrows t first stop
    let N := (flatten t).length
    Sound operations v.1 ∧ flatten v.1=((flatten t).drop first).take (stop-first) ∧
    v.2≤8*(Nat.clog 2 (N+1)+1)^2 := by
  let rest:=(divide operations t first).2
  obtain ⟨_,good,_,parts,cost⟩:=divide_cost t first ok
  change Sound operations rest at good
  change flatten rest=(flatten t).drop first at parts
  obtain ⟨front,_,shape,_,cost2⟩:=divide_cost rest (stop-first) good
  refine ⟨front,by change flatten (divide operations rest (stop-first)).1 = _;simpa only [parts] using shape,?_⟩
  let N:=(flatten t).length
  have tbound:=balance t ok N le_rfl
  have rbound:=balance rest good N (by rw [parts,List.length_drop];exact Nat.sub_le ..)
  change readSplit t first+readSplit rest (stop-first)≤8*(Nat.clog 2 (N+1)+1)^2
  have c1 : 4*(height t+1)^2≤4*(Nat.clog 2 (N+1)+1)^2 := by gcongr
  have c2 : 4*(height rest+1)^2≤4*(Nat.clog 2 (N+1)+1)^2 := by gcongr
  omega

private theorem material_ok (tree : RowSeq) (view : RowView) (width : ParseSymbol → ℕ)
    (ok : Sound operations tree) (rows : List ParseRunRow) (source : flatten tree=rows.map (encodeRow width))
    (N : ℕ) (cap : rows.length+view.left.length+view.right.length≤N) :
    let t:=materialize tree view width
    Sound operations t.1 ∧ flatten t.1=(view.rows rows).map (encodeRow width) ∧
    t.2≤8*(Nat.clog 2 (rows.length+1)+1)^2+(view.left.length+view.right.length)*(Nat.clog 2 (N+1)+1) := by
  let z:=subrows tree view.first view.stop
  let a:=attach false z.1 (view.left.map (encodeRow width))
  let b:=attach true a.1 ((view.right.map (encodeRow width)).reverse)
  have size : (flatten tree).length=rows.length := by simp [source]
  obtain ⟨sg,mid,spc⟩:=subrows_ok tree view.first view.stop ok
  change Sound operations z.1 at sg
  change flatten z.1=_ at mid
  change z.2≤_ at spc
  have sub : (flatten z.1).length≤rows.length := by rw [mid];simp only [List.length_take,List.length_drop,size];omega
  obtain ⟨ag,af,ac⟩:=attach_ok false z.1 (view.left.map (encodeRow width)) sg N (by simp;omega)
  change Sound operations a.1 at ag
  change flatten a.1=view.left.map (encodeRow width)++flatten z.1 at af
  change a.2≤_ at ac
  obtain ⟨bg,bf,bc⟩:=attach_ok true a.1 ((view.right.map (encodeRow width)).reverse) ag N
    (by simp [af];omega)
  change Sound operations b.1 at bg
  change flatten b.1=flatten a.1++((view.right.map (encodeRow width)).reverse).reverse at bf
  change b.2≤_ at bc
  refine ⟨bg,?_,?_⟩
  · change flatten b.1=_
    rw [bf,af,mid,source,List.reverse_reverse]
    simp only [RowView.rows,List.map_append,List.map_take,List.map_drop]
  · change z.2+a.2+b.2≤_
    simp only [List.length_reverse,List.length_map] at bc ac
    rw [size] at spc
    rw [Nat.add_mul]
    omega

set_option maxHeartbeats 1000000 in
theorem solution (w : List ParseSymbol) (ops : List FragmentPass) (l r alpha reach : ℕ)
    (order : l≤r) (bound : r≤w.length) (tree : RowSeq) (width : ParseSymbol→ℕ)
    (ready : Sound operations tree) (source : flatten tree=(parseRuns (topLayer w ops)).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let top:=topLayer w ops
    let n:=(parseRuns top).length
    let h:=ops.length
    let buffer:=2*(h+1)
    let path:=Nat.clog 2 (n+buffer+1)+1
    let data:=edgeQuery tree (build w ops).rows (makeRow .runs top) ops width l r alpha reach
    data.1=centers (topLayer (layerSlice w l r) ops) h alpha reach ∧
    data.2.1≤(h+1)*(h+4) ∧
    data.2.2.1≤8*(Nat.clog 2 (n+1)+1)^2+buffer*path ∧
    data.2.2.2≤(2*(h+reach+1))*path := by
  intro top n h buffer path data
  let z:=sliceView w ops l r
  let v:=rowView (makeRow .runs top) z.1
  let t:=materialize tree v width
  let s:=topLayer (layerSlice w l r) ops
  have fr:=indexed_two_fringe_substring w ops l r order bound
  obtain ⟨_,_,_,zlen,zc,rows,_,_,small⟩:=fr
  change v.rows (parseRuns top)=parseRuns s at rows
  change v.left.length+v.right.length≤buffer at small
  change z.1.fringe≤2*h at zlen
  change z.2≤h*(h+3) at zc
  have enc : encodeRow width=packed := by funext row; simp [encodeRow,packed,widths]
  obtain ⟨sound,contents,work⟩ := material_ok tree v width ready (parseRuns top) (by rwa [enc]) (n+buffer) (by change n+_+_≤n+buffer;omega)
  change Sound operations t.1 at sound
  change flatten t.1=(v.rows (parseRuns top)).map (encodeRow width) at contents
  change t.2≤8*(Nat.clog 2 (n+1)+1)^2+(v.left.length+v.right.length)*path at work
  rw [rows,enc] at contents
  obtain ⟨exactRows,_,workRows,_⟩:=indexed_anchor_edge_rows s t.1 h alpha reach sound contents
  have len : (flatten t.1).length≤n+buffer := by
    rw [contents,List.length_map,←rows,RowView.rows]
    simp only [List.length_append,List.length_take,List.length_drop]
    change _+min _ (n-v.first)+_≤n+buffer
    omega
  have ht:=balance t.1 sound (n+buffer) len
  refine ⟨exactRows,?_,?_,?_⟩
  · change z.2+z.1.fringe+4≤(h+1)*(h+4);nlinarith
  · change t.2≤_
    exact work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right path small) _)
  · change (select t.1 h alpha reach).2≤_
    exact workRows.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))
