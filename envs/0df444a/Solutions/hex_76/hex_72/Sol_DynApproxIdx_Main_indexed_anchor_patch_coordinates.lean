-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_anchor_patch_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:33:48.158866+00:00
-- url     : https://prove2.me/submissions/e4584e7f-c2c4-454f-9af3-60b1967a33aa

import Definitions.hex_64.hex_b9.Def_DynApproxIdx_Main_AnchorPatchCoordinates
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.ClippedAnchor
open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.AnchorPatchCoordinates PMEdits.Main
private abbrev W:=List ParseSymbol
private abbrev vol (s : W):=(fragmentSpelling s).length
private theorem offset_length (n r : ℕ) : (offsets n r).length ≤ 2*(r+1) := by
  simp [offsets]; omega

private theorem offset_mem (n r j : ℕ) :
    j∈offsets n r ↔ j<n ∧ (j≤r ∨ n ≤ j+r+1) := by
  simp only [offsets,List.mem_append,List.mem_range,List.mem_map]
  constructor
  · rintro (a|⟨b,lim,eq⟩) <;> omega
  · rintro ⟨lim,left|right⟩
    · left; omega
    · by_cases lb : j < min n (r+1)
      · exact Or.inl lb
      · right
        exact ⟨j-(n-min (n-min n (r+1)) (r+1)),by omega,by omega⟩

private def stops (base : ℕ) : Rows → List ℕ
  | [] => []
  | row::rest => (base+row.2)::stops (base+row.2) rest

private theorem stops_shift (l : Rows) (d o : ℕ) :
    stops (d+o) l=(stops o l).map (d+·) := by
  induction l generalizing o with
  | nil => rfl
  | cons x xs ih => simp only [stops,List.map_cons,Nat.add_assoc,ih]

private theorem table_rows (s : W) :
    expand (parseRuns s)=s ∧ (layerRunEnds s).map (·+1)=stops 0 (parseRuns s) ∧
      ∀ row∈parseRuns s, 0<row.2 := by
  induction s with
  | nil => simp [expand,parseRuns,stops,layerRunEnds]
  | cons x xs ih =>
    obtain ⟨de,ends,pos⟩ := ih
    cases h : parseRuns xs with
    | nil =>
      have nil : xs=[] := by simpa [h,expand] using de.symm
      subst xs
      simp [expand,parseRuns,stops,layerRunEnds]
    | cons row rest =>
      obtain ⟨y,n⟩ := row
      have npos : 0<n := pos (y,n) (by simp [h])
      rw [h] at de ends
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt npos)
      have hd : xs.head?=some y := by
        rw [←de];simp [expand,List.replicate_succ]
      have move : (stops 0 ((y,m+1)::rest)).map (1+·)=stops 0 ((y,m+1+1)::rest) := by
        simp only [stops,Nat.zero_add,List.map_cons]
        rw [show m+1+1=1+(m+1) by omega,stops_shift rest 1 (m+1)]
      have mapEnds : ((layerRunEnds xs).map (1+·)).map (·+1)=((layerRunEnds xs).map (·+1)).map (1+·) := by
        simp only [List.map_map,Function.comp_def,Nat.add_assoc]
      by_cases eq : x=y
      · subst y
        simp only [parseRuns,h,if_true,layerRunEnds,hd,mapEnds,ends,move,true_and]
        refine ⟨?_,?_⟩
        · rw [←de];simp [expand,List.replicate_succ]
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · omega
          · exact pos row (by simp [h,memb])
      · simp only [parseRuns,h,if_neg eq,layerRunEnds,hd,Option.some.injEq,Ne.symm eq,if_false,List.map_cons,Nat.zero_add,mapEnds,ends]
        refine ⟨?_,?_,?_⟩
        · rw [←de];simp [expand]
        · change 1::(stops 0 ((y,m+1)::rest)).map (1+·)=1::stops 1 ((y,m+1)::rest)
          exact congrArg (1::·) (by simpa using (stops_shift ((y,m+1)::rest) 1 0).symm)
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · exact Nat.zero_lt_succ 0
          · exact pos row (by simpa [h] using memb)

private theorem raw_center (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    endpoint s ((expand pre).length+j)=vol (expand pre)+(j+1)*x.spell.length := by
  have de := (table_rows s).1.symm
  rw [row] at de
  have eq : s=expand pre++(List.replicate n x++expand post) := by simpa [expand] using de
  rw [endpoint,eq,Nat.add_assoc,List.take_length_add_append,
      List.take_append_of_le_length (by simp;omega : j+1 ≤ (List.replicate n x).length)]
  simp [vol,fragmentSpelling,List.take_replicate,min_eq_left (show j+1 ≤ n by omega),List.flatMap_replicate,List.length_flatten]


private theorem weight_append (a b : List NumericRow) : weight (a++b)=weight a+weight b := by simp [weight]
private theorem weight_map (rows : Rows) : weight (rows.map packed)=vol (expand rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp [weight,vol,expand,fragmentSpelling,packed,List.flatMap_replicate,List.length_flatten] at ih ⊢
    omega

private theorem cached (t : RowTree) (h : ℕ) (g : Good operations h t) :
    t.measure=weight t.contents ∧ t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count := by
  have ⟨sm,hi,cn,low,_,_⟩ := (measured_sequence_splice NumericRow ℕ operations weight (fun x => by simp [weight,operations])
    weight_append).2 h t g
  exact ⟨sm,hi,cn,low⟩

private theorem take_shift (a b : List NumericRow) (n : ℕ) (lo : a.length ≤ n) :
    weight ((a++b).take n)=weight a+weight (b.take (n-a.length)) := by
  nth_rw 1 [←Nat.add_sub_of_le lo]
  rw [List.take_length_add_append,weight_append]

private theorem read_spec (t : RowTree) (h : ℕ) (g : Good operations h t) (off q : ℕ) (valid : q<t.count) :
    (lookup off q t).1=(off+weight (t.contents.take q),t.contents[q]'(by rw [←(cached t h g).2.2.1];exact valid)) ∧
      (lookup off q t).2=h+1 := by
  induction g generalizing off q with
  | leaf x =>
    have zero : q=0 := by change q<1 at valid;omega
    simp [zero,tip,Tree.contents,lookup,weight]
  | @two h a b ga gb ia ib =>
    change q<a.count+b.count at valid
    obtain ⟨ma,_,ca,_⟩ := cached a h ga
    obtain ⟨_,_,cb,_⟩ := cached b h gb
    simp only [pair,lookup,Tree.contents,operations]
    by_cases small : q<a.count
    · have qc : q<a.contents.length := by omega
      rw [if_pos small,List.take_append_of_le_length qc.le,List.getElem_append_left qc]
      obtain ⟨read,time⟩ := ia off q small
      simp [read,time]
    · have wide : a.contents.length ≤ q := by omega
      rw [if_neg small,take_shift _ _ _ wide,List.getElem_append_right wide]
      obtain ⟨read,time⟩ := ib (off+a.measure) (q-a.count) (by omega)
      rw [read,time]
      simp [ma,ca,Nat.add_assoc]
  | @three h a b c ga gb gc ia ib ic =>
    change q<a.count+b.count+c.count at valid
    obtain ⟨ma,_,ca,_⟩ := cached a h ga
    obtain ⟨mb,_,cb,_⟩ := cached b h gb
    obtain ⟨_,_,cc,_⟩ := cached c h gc
    simp only [triple,lookup,Tree.contents,operations,List.append_assoc]
    by_cases small : q<a.count
    · have qc : q<a.contents.length := by omega
      rw [if_pos small,List.take_append_of_le_length qc.le,List.getElem_append_left qc]
      obtain ⟨read,time⟩ := ia off q small
      simp [read,time]
    · have wide : a.contents.length ≤ q := by omega
      rw [if_neg small,take_shift _ _ _ wide,List.getElem_append_right wide]
      by_cases mid : q<a.count+b.count
      · have qb : q-a.contents.length<b.contents.length := by omega
        rw [if_pos mid,List.take_append_of_le_length qb.le,List.getElem_append_left qb]
        obtain ⟨read,time⟩ := ib (off+a.measure) (q-a.count) (by omega)
        rw [read,time]
        simp [ma,ca,Nat.add_assoc]
      · have qb : b.contents.length ≤ q-a.contents.length := by omega
        rw [if_neg mid,take_shift _ _ _ qb,List.getElem_append_right qb]
        obtain ⟨read,time⟩ := ic (off+a.measure+b.measure) (q-(a.count+b.count)) (by omega)
        rw [read,time]
        simp [ma,mb,ca,cb,Nat.add_assoc,Nat.sub_sub]

private theorem chunk_limit (a r : ℕ) (p l s : Rows) : (chunk a r p l s).length ≤ l.length*(2*(a+1)) := by
  induction l generalizing p with
  | nil => simp [chunk]
  | cons x xs ih =>
    rw [chunk,List.length_append]
    have part : (rowEntries a r p x (xs++s)).length≤2*(a+1) := by simpa [rowEntries] using offset_length x.2 a
    have rest := ih (p++[x])
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega

private theorem chunk_append (a r : ℕ) (p u v f : Rows) :
    chunk a r p (u++v) f=chunk a r p u (v++f)++chunk a r (p++u) v f := by
  induction u generalizing p with
  | nil => simp [chunk]
  | cons x xs ih => simp [chunk,ih,List.append_assoc]

private theorem common_right (a r : ℕ) (p first kept old new : Rows) (bound : r≤kept.length) :
    chunk a r p first (kept++old)=chunk a r p first (kept++new) := by
  induction first generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [chunk,chunk,ih (p++[x])]
    congr 1
    unfold rowEntries
    rw [←List.append_assoc xs kept old,←List.append_assoc xs kept new,
      List.take_append_of_le_length (by simp;omega : r≤(xs++kept).length),
      List.take_append_of_le_length (by simp;omega : r≤(xs++kept).length)]

private theorem common_left (a r : ℕ) (old new kept l f : Rows) (bound : r≤kept.length) :
    chunk a r (old++kept) l f=chunk a r (new++kept) l f := by
  induction l generalizing kept with
  | nil => rfl
  | cons x xs ih =>
    rw [chunk,chunk,List.append_assoc old kept [x],List.append_assoc new kept [x],ih (kept++[x]) (by simp;omega)]
    congr 1
    unfold rowEntries takeLast
    rw [List.reverse_append,List.reverse_append,
      List.take_append_of_le_length (by simpa using bound : r≤kept.reverse.length),
      List.take_append_of_le_length (by simpa using bound : r≤kept.reverse.length)]


private theorem total_raw (tree : RowSeq) (ok : Sound operations tree) (rows : Rows)
    (source : flatten tree=rows.map packed) : counted tree=rows.length := by
  cases tree with
  | none => have eq : rows=[] := by simpa [flatten] using source.symm
            simp [counted,eq]
  | some t =>
    have data:=(cached t t.height (ok t rfl)).2.2.1
    have seq : t.contents=rows.map packed := by simpa [flatten] using source
    simpa [counted,seq] using data

private theorem raw_read (tree : RowSeq) (ok : Sound operations tree) (rows : Rows)
    (source : flatten tree=rows.map packed) (q : ℕ) (valid : q<rows.length) :
    (read tree q).1=(vol (expand (rows.take q)),packed rows[q]) ∧ (read tree q).2=height tree+1 := by
  have count:=total_raw tree ok rows source
  cases tree with
  | none => simp [counted] at count;omega
  | some t =>
    change t.count=rows.length at count
    have eq : t.contents=rows.map packed := by simpa [flatten] using source
    have ⟨entry,cost⟩ := read_spec t t.height (ok t rfl) 0 q (by omega)
    refine ⟨?_,cost⟩
    change (lookup 0 q t).1=_
    rw [entry]
    simp [eq,←List.map_take,weight_map]

private theorem raw_origin (tree : RowSeq) (ok : Sound operations tree) (rows : Rows)
    (source : flatten tree=rows.map packed) (q : ℕ) :
    (origin tree q).1=vol (expand (rows.take q)) ∧ (origin tree q).2 ≤ height tree+1 := by
  have count:=total_raw tree ok rows source
  by_cases inside : q<rows.length
  · have ⟨val,cost⟩:=raw_read tree ok rows source q inside
    simp [origin,count,inside,val,cost]
  · have cover : rows.take q=rows := List.take_of_length_le (by omega)
    simp only [origin,count,if_neg inside,cover]
    cases tree with
    | none =>
      have empty : rows=[] := by simpa [flatten] using source.symm
      simp [empty,expand,vol,fragmentSpelling]
    | some t =>
      have eq : t.contents=rows.map packed := by simpa [flatten] using source
      simpa only [Option.map_some,Option.getD_some,(cached t t.height (ok t rfl)).1,eq,weight_map,true_and] using (by omega : 1≤ height (some t)+1)

private theorem spell_app (a b : W) : fragmentSpelling (a++b)=fragmentSpelling a++fragmentSpelling b := by simp [fragmentSpelling]
private theorem spelled_expand (p q : Rows) : fragmentSpelling (expand (p++q))=fragmentSpelling (expand p)++fragmentSpelling (expand q) := by
  simp [expand,fragmentSpelling]
private theorem letter_slice (a b c : List ℕ) : frag (a++b++c) a.length (a++b).length=b := by
  simp [frag,List.append_assoc]

private theorem row_ends (s : W) (pre post : Rows) (x : ParseSymbol) (n j reach : ℕ)
    (shape : parseRuns s=pre++(x,n)::post) (valid : j<n) :
    let lo:=vol (expand ((parseRuns s).take (pre.length-reach)))
    let mid:=vol (expand pre)+(j+1)*x.spell.length
    let hi:=vol (expand ((parseRuns s).take (pre.length+1+reach)))
    (frag (fragmentSpelling s) lo mid,frag (fragmentSpelling s) mid hi)=
       (fragmentSpelling (expand (takeLast pre reach)++List.replicate (j+1) x),
        fragmentSpelling (List.replicate (n-(j+1)) x++expand (post.take reach))) := by
  let L:=pre.take (pre.length-reach)
  let B:=takeLast pre reach
  let E:=post.take reach
  let F:=post.drop reach
  let C:=List.replicate (j+1) x
  let D:=List.replicate (n-(j+1)) x
  let A:=fragmentSpelling (expand L)
  let U:=fragmentSpelling (expand B++C)
  let V:=fragmentSpelling (D++expand E)
  let Z:=fragmentSpelling (expand F)
  have cutPre : pre=L++B := by simp [L,B,takeLast,List.take_reverse]
  have cutPost : post=E++F := (List.take_append_drop ..).symm
  have cutRun : List.replicate n x=C++D := by simp [C,D,show j+1+(n-(j+1))=n by omega]
  have front : vol (expand ((parseRuns s).take (pre.length-reach)))=A.length := by
    rw [shape,List.take_append_of_le_length (Nat.sub_le ..)]
  have spellPre : fragmentSpelling (expand pre)=A++fragmentSpelling (expand B) := by rw [cutPre,spelled_expand]
  have mid : vol (expand pre)+(j+1)*x.spell.length=(A++U).length := by
    have cw : (fragmentSpelling C).length=(j+1)*x.spell.length := by
      simp [C,fragmentSpelling,List.flatMap_replicate,List.length_flatten]
    change (fragmentSpelling (expand pre)).length+_=(A++U).length
    rw [spellPre]
    simp only [U,spell_app,List.length_append,cw]
    omega
  have back : vol (expand ((parseRuns s).take (pre.length+1+reach)))=(A++U++V).length := by
    rw [shape,show pre.length+1+reach=pre.length+(reach+1) by omega,List.take_length_add_append,List.take_succ_cons]
    change (fragmentSpelling (expand (pre++(x,n)::E))).length=_
    rw [spelled_expand,spellPre,show expand ((x,n)::E)=List.replicate n x++expand E from rfl,cutRun]
    simp only [U,V,spell_app,List.length_append]
    omega
  have spelled : fragmentSpelling s=A++U++V++Z := by
    have all:=(table_rows s).1.symm
    rw [shape] at all
    rw [all,spelled_expand]
    change fragmentSpelling (expand pre)++fragmentSpelling (List.replicate n x++expand post)=_
    rw [spellPre,cutRun,cutPost]
    simp only [U,V,Z,spell_app,spelled_expand,List.append_assoc]
  dsimp only
  rw [front,mid,back,spelled]
  change (frag (A++U++V++Z) A.length (A++U).length,frag (A++U++V++Z) (A++U).length (A++U++V).length)=(U,V)
  rw [show A++U++V++Z=A++U++(V++Z) by simp [List.append_assoc],letter_slice A U (V++Z)]
  simp only [←List.append_assoc,letter_slice]

private theorem emit_ok (tree : RowSeq) (s : W) (pre post : Rows) (row : Row) (alpha reach : ℕ)
    (ok : Sound operations tree) (source : flatten tree=(parseRuns s).map packed)
    (shape : parseRuns s=pre++row::post) :
    let data:=emit tree pre.length alpha reach
    data.1.map (Span.entry (fragmentSpelling s))=rowEntries alpha reach pre row post ∧
    data.2≤3*(height tree+1) := by
  have within : pre.length<(parseRuns s).length := by simp [shape]
  have atRow : (parseRuns s)[pre.length]=row := by simp [shape]
  obtain ⟨reading,time⟩:=raw_read tree ok (parseRuns s) source pre.length within
  rw [atRow,shape,List.take_left] at reading
  obtain ⟨ll,lt⟩:=raw_origin tree ok (parseRuns s) source (pre.length-reach)
  obtain ⟨rr,rt⟩:=raw_origin tree ok (parseRuns s) source (pre.length+1+reach)
  refine ⟨?_,?_⟩
  · simp only [emit,reading,packed,List.map_map,rowEntries]
    apply List.map_congr_left
    intro j item
    have jn:=((offset_mem ..).mp item).1
    change (j,frag (fragmentSpelling s) _ _,frag (fragmentSpelling s) _ _) = (j,_,_)
    rw [ll,rr]
    exact congrArg (j,·) (row_ends s pre post row.1 row.2 j reach shape jn)
  · change (read tree pre.length).2+(origin tree (pre.length-reach)).2+(origin tree (pre.length+1+reach)).2≤_
    omega

private theorem collect_ok (tree : RowSeq) (s : W) (mid pre post : Rows) (alpha reach : ℕ)
    (ok : Sound operations tree) (source : flatten tree=(parseRuns s).map packed)
    (shape : parseRuns s=pre++mid++post) :
    let v:=collect tree alpha reach mid.length pre.length
    v.1.map (Span.entry (fragmentSpelling s))=chunk alpha reach pre mid post ∧
    v.2≤ mid.length*(3*(height tree+1)) := by
  induction mid generalizing pre with
  | nil => simp [collect,chunk]
  | cons row mid ih =>
    obtain ⟨entries,time⟩:=emit_ok tree s pre (mid++post) row alpha reach ok source
      (by simpa only [List.append_assoc,List.cons_append] using shape)
    have restShape : parseRuns s=(pre++[row])++mid++post := by simpa [List.append_assoc] using shape
    obtain ⟨tail,tc⟩:=ih (pre++[row]) restShape
    simp only [List.length_append,List.length_singleton] at tail tc
    simp only [List.length_cons,collect,chunk,List.map_append,entries,tail,true_and,Nat.add_mul,one_mul]
    omega

private theorem band_ok (tree : RowSeq) (s : W) (pre changed post : Rows) (alpha reach : ℕ)
    (ok : Sound operations tree) (source : flatten tree=(parseRuns s).map packed)
    (shape : parseRuns s=pre++changed++post) :
    let L:=pre.take (pre.length-reach)
    let M:=pre.drop (pre.length-reach)++changed++post.take reach
    let R:=post.drop reach
    let z:=band tree pre.length changed.length alpha reach
    z.1.map (Span.entry (fragmentSpelling s))=chunk alpha reach L M R ∧
    z.1.length≤(changed.length+2*reach)*(2*(alpha+1)) ∧
    z.2≤(changed.length+2*reach)*(3*(height tree+1)) := by
  intro L M R z
  have big : parseRuns s=L++M++R := by
    have re : L++M++R=(pre.take (pre.length-reach)++pre.drop (pre.length-reach))++changed++(post.take reach++post.drop reach) := by
      simp only [L,M,R,List.append_assoc]
    rw [re,List.take_append_drop,List.take_append_drop];exact shape
  obtain ⟨eq,readcost⟩ := collect_ok tree s M L R alpha reach ok source big
  have n:=total_raw tree ok (parseRuns s) source
  have size : M.length≤ changed.length+2*reach := by simp [M];omega
  have left : pre.length-reach=L.length := by simp [L]
  have span : min (counted tree) (pre.length+changed.length+reach)-(pre.length-reach)=M.length := by
    rw [n,shape];simp [M];omega
  have bandEq : z=collect tree alpha reach M.length L.length := by
    change collect tree alpha reach _ _=_
    rw [span,left]
  rw [bandEq]
  refine ⟨eq,?_,readcost.trans (Nat.mul_le_mul_right _ size)⟩
  have lengths:=congrArg List.length eq
  simp only [List.length_map] at lengths
  rw [lengths]
  exact (chunk_limit ..).trans (Nat.mul_le_mul_right _ size)

theorem solution (alpha reach : ℕ) (u v : List ParseSymbol) (before after : RowSeq)
    (leftReady : Sound operations before) (rightReady : Sound operations after)
    (leftRows : flatten before=(parseRuns u).map packed) (rightRows : flatten after=(parseRuns v).map packed)
    (start oldCount newCount : ℕ)
    (patch : ∃ (p a b s : Rows), p.length=start ∧ a.length=oldCount ∧ b.length=newCount ∧
      parseRuns u=p++a++s ∧ parseRuns v=p++b++s) :
    let old:=band before start oldCount alpha reach
    let new:=band after start newCount alpha reach
    ∃ commonP commonS : List Entry,
      catalog u alpha reach=commonP++old.1.map (Span.entry (fragmentSpelling u))++commonS ∧
      catalog v alpha reach=commonP++new.1.map (Span.entry (fragmentSpelling v))++commonS ∧
      old.1.length≤(oldCount+2*reach)*(2*(alpha+1)) ∧ new.1.length≤(newCount+2*reach)*(2*(alpha+1)) ∧
      old.2≤(oldCount+2*reach)*(3*(height before+1)) ∧ new.2≤(newCount+2*reach)*(3*(height after+1)) := by
  obtain ⟨p,a,b,s,rfl,rfl,rfl,oldRows,newRows⟩:=patch
  let L:=p.take (p.length-reach)
  let lp:=p.drop (p.length-reach)
  let rs:=s.take reach
  let R:=s.drop reach
  have pe : p=L++lp := (List.take_append_drop ..).symm
  have se : s=rs++R := (List.take_append_drop ..).symm
  let head (w : Rows) := chunk alpha reach [] L (lp++w++rs++R)
  let middle (w : Rows) := chunk alpha reach L (lp++w++rs) R
  let tail (w : Rows) := chunk alpha reach (L++lp++w++rs) R []
  have decomp (w : Rows) : chunk alpha reach [] (p++w++s) []=head w++middle w++tail w := by
    conv_lhs => rw [pe,se,show L++lp++w++(rs++R)=L++(lp++w++rs)++R by simp [List.append_assoc]]
    rw [chunk_append alpha reach [] (L++(lp++w++rs)) R [],chunk_append alpha reach [] L (lp++w++rs) (R++[])]
    simp [head,middle,tail,List.append_assoc]
  have commonHead : head a=head b := by
    by_cases cap : reach≤ p.length
    · have h : reach≤ lp.length := by simp [lp];omega
      simpa only [head,List.append_assoc] using common_right alpha reach [] L lp (a++(rs++R)) (b++(rs++R)) h
    · have z : L=[] := by simp [L,show p.length-reach=0 by omega]
      simp [head,z,chunk]
  have commonTail : tail a=tail b := by
    by_cases cap : reach≤ s.length
    · have h : reach≤ rs.length := by simp [rs,cap]
      exact common_left alpha reach (L++lp++a) (L++lp++b) rs R [] h
    · have z : R=[] := List.drop_of_length_le (by omega)
      simp [tail,z,chunk]
  obtain ⟨o,olen,oc⟩:=band_ok before u p a s alpha reach leftReady leftRows oldRows
  obtain ⟨n,nlen,nc⟩:=band_ok after v p b s alpha reach rightReady rightRows newRows
  refine ⟨head a,tail a,?_,?_,olen,nlen,oc,nc⟩
  · rw [catalog,oldRows,o];exact decomp a
  · rw [catalog,newRows,n,commonHead,commonTail];exact decomp b
