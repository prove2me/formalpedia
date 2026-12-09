-- Prove2me | solution 1 for DynApproxIdx.Main.located_anchor_catalog_surgery
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:40:06.451101+00:00
-- url     : https://prove2.me/submissions/e5f75088-e32d-494f-90b8-7cc5c9f4f668

import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Definitions.hex_03.hex_93.Def_DynApproxIdx_Main_LocatedAnchorCatalog
import Theorems.hex_c8.hex_43.Thm_DynApproxIdx_Main_measured_anchor_catalog_edit
import Theorems.hex_7f.hex_27.Thm_DynApproxIdx_Main_measured_anchor_position_transport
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


open DynApproxIdx.Main.MeasuredAnchorPositionTransport DynApproxIdx.Main.LocatedAnchorCatalog 
open DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.IndexedFragmentKeys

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


private theorem top_spell (u : W) (p : List FragmentPass) : fragmentSpelling (topLayer u p)=fragmentSpelling u := by
  induction p generalizing u with
  | nil => rfl
  | cons f p ih => exact (ih (f.apply u)).trans (pass_spelling f u)

private theorem letters_spell (T : List ℕ) : fragmentSpelling (T.map ParseSymbol.letter)=T := by
  induction T with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

private theorem vals (s : W) (p : ParseSymbol × ℕ) (hp : p∈parseRuns s) :
    0 < p.2 ∧ p.1∈s := by
  induction s with
  | nil => simp [parseRuns] at hp
  | cons x xs ih =>
    cases eq : parseRuns xs with
    | nil =>
      have ep : p=(x,1) := by simpa [parseRuns,eq] using hp
      simp [ep]
    | cons h tail =>
      obtain ⟨y,n⟩ := h
      by_cases xy : x=y
      · simp only [parseRuns,eq,if_pos xy,List.mem_cons] at hp
        rcases hp with rfl | m
        · simp
        · have e := ih (by simp [eq,m])
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩
      · simp only [parseRuns,eq,if_neg xy] at hp
        rcases List.mem_cons.mp hp with rfl | prev
        · simp
        · have e := ih (by simpa [eq] using prev)
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩

private def positive (s : W) := ∀ x∈s, 0 < x.spell.length

private theorem keep_positive (op : FragmentPass) (s : W) (all : positive s) : positive (op.apply s) := by
  cases op with
  | runs =>
    intro x h
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
    have e := vals _ _ mem
    simpa [ParseSymbol.spell] using Nat.mul_pos e.1 (all _ e.2)
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => exact all
    | case2 x => exact all
    | case3 x y xs hit ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_pos hit]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · have ht := all x (by simp)
        simpa [ParseSymbol.spell] using Nat.add_pos_left ht y.spell.length
      · apply ih _ z rest
        intro z hz; apply all z; simp [hz]
    | case4 x y xs miss ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_neg miss]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact all _ (by simp)
      · apply ih _ z rest
        intro z hz; exact all _ (List.mem_cons_of_mem _ hz)


private theorem top_positive (s : W) (ops : List FragmentPass) (good : positive s) : positive (topLayer s ops) := by
  induction ops generalizing s with
  | nil=>exact good
  | cons op ops ih=>exact ih (op.apply s) (keep_positive op s good)
private theorem base_positive (T : List ℕ) : positive (T.map ParseSymbol.letter) := by
  intro x hx;obtain ⟨l,_,rfl⟩:=List.mem_map.mp hx;simp [ParseSymbol.spell]


private def centersOf (a : ℕ) (pre : Rows) : Rows→List ℕ
  | []=>[]
  | row::rs=>(offsets row.2 a).map (rawCenter pre row) ++ centersOf a (pre++[row]) rs

private theorem physical_centers (tree : RowSeq) (s : W) (mid pre post : Rows) (alpha reach : ℕ)
    (ok : Sound operations tree) (source : flatten tree=(parseRuns s).map packed)
    (shape : parseRuns s=pre++mid++post) :
    (collect tree alpha reach mid.length pre.length).1.map Span.center=centersOf alpha pre mid := by
  induction mid generalizing pre with
  | nil=>rfl
  | cons row mid ih=>
    have exactRow : parseRuns s=pre++row::(mid++post) := by simpa only [List.append_assoc,List.cons_append] using shape
    have within : pre.length<(parseRuns s).length := by simp [exactRow]
    have atRow : (parseRuns s)[pre.length]=row := by simp [exactRow]
    obtain ⟨reading,_⟩:=raw_read tree ok (parseRuns s) source pre.length within
    rw [atRow,exactRow,List.take_left] at reading
    have tail:=ih (pre++[row]) (by simpa [List.append_assoc] using shape)
    simp only [List.length_append,List.length_singleton] at tail
    simp only [collect,List.length_cons,centersOf,List.map_append,tail,List.append_cancel_right_eq]
    simp only [AnchorPatchCoordinates.emit,reading,packed,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j _;simp [rawCenter,rowVolume,weight_map]

private theorem join_labels (xs : List Span) (w : List ℕ) :
    xs.map (render w)=List.zip (xs.map Span.center) (xs.map (Span.entry w)) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [render,ih]

private theorem rendered (tree : RowSeq) (s : W) (mid pre post : Rows) (alpha reach : ℕ)
    (ok : Sound operations tree) (source : flatten tree=(parseRuns s).map packed)
    (shape : parseRuns s=pre++mid++post) (text : List ℕ) (spells : fragmentSpelling s=text) :
    (collect tree alpha reach mid.length pre.length).1.map (render text)=
      List.zip (centersOf alpha pre mid) (chunk alpha reach pre mid post) := by
  rw [←spells,join_labels,physical_centers tree s mid pre post alpha reach ok source shape,
    (collect_ok tree s mid pre post alpha reach ok source shape).1]

private theorem shifted_centers (P Q mid : Rows) (a : ℕ) (m : ℕ→ℕ)
    (rel : ∀ l row r, mid=l++row::r → ∀ j<row.2,m (rawCenter (P++l) row j)=rawCenter (Q++l) row j) :
    (centersOf a P mid).map m=centersOf a Q mid := by
  induction mid generalizing P Q with
  | nil=>rfl
  | cons row mid ih=>
    simp only [centersOf,List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j matchAt
      have h:=rel [] row mid rfl j ((offset_mem ..).mp matchAt).1
      simpa only [List.append_nil,Function.comp_apply] using h
    · apply ih
      intro u x v shape j bound
      have h:=rel (row::u) x v (by simp [shape]) j bound
      simpa only [List.append_assoc,List.singleton_append] using h

private theorem pair_shift (xs : List ℕ) (ks : List Entry) (edits : List (Bool×ℕ)) :
    (List.zip xs ks).map (drift edits)=List.zip (xs.map (FrozenAnchorCoordinates.moved edits)) ks := by
  induction xs generalizing ks with
  | nil=>simp
  | cons x xs ih=>cases ks <;> simp [drift,ih]

private theorem collect_split (t : RowSeq) (a r x y i : ℕ) :
    (collect t a r (x+y) i).1=(collect t a r x i).1++(collect t a r y (i+x)).1 := by
  induction x generalizing i with
  | zero=>simp [collect]
  | succ x ih=>rw [Nat.succ_add,collect,collect,ih];simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem three_chunks (t : RowSeq) (rows : Rows) (alpha reach : ℕ) (ok : Sound operations t)
    (src : flatten t=rows.map packed) (L M R : Rows) (shape : rows=L++M++R) (w : List ℕ) :
    snapshot t w alpha reach=
      (collect t alpha reach L.length 0).1.map (render w)++
      (collect t alpha reach M.length L.length).1.map (render w)++
      (collect t alpha reach R.length (L++M).length).1.map (render w) := by
  have n:=total_raw t ok rows src
  rw [shape,List.length_append,List.length_append] at n
  simp only [snapshot,n,collect_split,List.map_append,Nat.zero_add,List.length_append]

private theorem exact_band (tree : RowSeq) (rows pre changed post : Rows) (alpha reach : ℕ) (ok : Sound operations tree)
    (src : flatten tree=rows.map packed) (shape : rows=pre++changed++post) :
    let L:=pre.take (pre.length-reach)
    let M:=pre.drop (pre.length-reach)++changed++post.take reach
    band tree pre.length changed.length alpha reach=collect tree alpha reach M.length L.length := by
  intro L M
  have total:=total_raw tree ok rows src
  have first : pre.length-reach=L.length := by simp [L]
  have span : min (counted tree) (pre.length+changed.length+reach)-(pre.length-reach)=M.length := by rw [total,shape];simp [M];omega
  change collect tree alpha reach _ _=_
  rw [span,first]

private theorem surgery (u v : W) (T U : List ℕ) (p a b post : Rows) (before after : RowSeq) (alpha r : ℕ)
    (og : Sound operations before) (ng : Sound operations after)
    (os : flatten before=(parseRuns u).map packed) (ns : flatten after=(parseRuns v).map packed)
    (prev : parseRuns u=p++a++post) (next : parseRuns v=p++b++post)
    (oldSpell : fragmentSpelling u=T) (newSpell : fragmentSpelling v=U) (edits : List (Bool×ℕ))
    (prefixMoves : ∀ l row s,p=l++row::s → ∀ j<row.2,FrozenAnchorCoordinates.moved edits (rawCenter l row j)=rawCenter l row j)
    (suffixMoves : ∀ l row s,post=l++row::s → ∀ j<row.2,
      FrozenAnchorCoordinates.moved edits (rawCenter (p++a++l) row j)=rawCenter (p++b++l) row j) :
    ∃ head tail : List Located,
      snapshot before T alpha r=head++(band before p.length a.length alpha r).1.map (render T)++tail ∧
      snapshot after U alpha r=head.map (drift edits)++(band after p.length b.length alpha r).1.map (render U)++tail.map (drift edits) := by
  let L:=p.take (p.length-r)
  let lp:=p.drop (p.length-r)
  let rs:=post.take r
  let R:=post.drop r
  let M (m : Rows):=lp++m++rs
  have pe : L++lp=p := List.take_append_drop .. 
  have se : rs++R=post := List.take_append_drop ..
  have group m : L++M m=p++m++rs := by simp only [M,←List.append_assoc,pe]
  have clear m : L++M m++R=p++m++post := by rw [group,List.append_assoc,se]
  have beforeShape : parseRuns u=L++M a++R := prev.trans (clear a).symm
  have afterShape : parseRuns v=L++M b++R := next.trans (clear b).symm
  have band0:=exact_band before _ p a post alpha r og os prev
  have band1:=exact_band after _ p b post alpha r ng ns next
  change band before p.length a.length alpha r=collect before alpha r (M a).length L.length at band0
  change band after p.length b.length alpha r=collect after alpha r (M b).length L.length at band1
  let head (tree : RowSeq) (w : List ℕ):=(collect tree alpha r L.length 0).1.map (render w)
  let tail (tree : RowSeq) (m : Rows) (w : List ℕ):=(collect tree alpha r R.length (L++M m).length).1.map (render w)
  have oldParts:=three_chunks before _ alpha r og os L (M a) R beforeShape T
  have newParts:=three_chunks after _ alpha r ng ns L (M b) R afterShape U
  have headKey : chunk alpha r [] L (M a++R)=chunk alpha r [] L (M b++R) := by
    by_cases cap : r≤p.length
    · have h : r≤lp.length := by simp [lp];omega
      simpa only [M,List.append_assoc] using common_right alpha r [] L lp (a++(rs++R)) (b++(rs++R)) h
    · have z : L=[] := by simp [L,show p.length-r=0 by omega]
      simp [z,chunk]
  have tailKey : chunk alpha r (L++M a) R []=chunk alpha r (L++M b) R [] := by
    rw [group,group]
    by_cases cap : r≤post.length
    · have h : r≤rs.length := by simp [rs,cap]
      exact common_left alpha r (p++a) (p++b) rs R [] h
    · have z : R=[] := List.drop_of_length_le (by omega)
      simp [z,chunk]
  have headC : (centersOf alpha [] L).map (FrozenAnchorCoordinates.moved edits)=centersOf alpha [] L := by
    apply shifted_centers
    intro ls row t eq j bound
    have split : p=ls++row::(t++lp) := by rw [←pe,eq];simp [List.append_assoc]
    simpa using prefixMoves ls row _ split j bound
  have tailC : (centersOf alpha (L++M a) R).map (FrozenAnchorCoordinates.moved edits)=centersOf alpha (L++M b) R := by
    apply shifted_centers
    intro ls row t eq j bound
    have split : post=(rs++ls)++row::t := by rw [←se,eq];simp [List.append_assoc]
    simpa only [group,List.append_assoc] using suffixMoves (rs++ls) row t split j bound
  have headForm (tree : RowSeq) (s : W) (m : Rows) (w : List ℕ) (g : Sound operations tree)
      (source : flatten tree=(parseRuns s).map packed) (shape : parseRuns s=L++M m++R) (spell : fragmentSpelling s=w) :
      head tree w=List.zip (centersOf alpha [] L) (chunk alpha r [] L (M m++R)) :=
    rendered tree s L [] (M m++R) alpha r g source (by simpa only [List.nil_append,List.append_assoc] using shape) w spell
  have tailForm (tree : RowSeq) (s : W) (m : Rows) (w : List ℕ) (g : Sound operations tree)
      (source : flatten tree=(parseRuns s).map packed) (shape : parseRuns s=L++M m++R) (spell : fragmentSpelling s=w) :
      tail tree m w=List.zip (centersOf alpha (L++M m) R) (chunk alpha r (L++M m) R []) :=
    rendered tree s R (L++M m) [] alpha r g source (by simpa using shape) w spell
  have H : (head before T).map (drift edits)=head after U := by
    rw [headForm before u a T og os beforeShape oldSpell,headForm after v b U ng ns afterShape newSpell,pair_shift,headC,headKey]
  have F : (tail before a T).map (drift edits)=tail after b U := by
    rw [tailForm before u a T og os beforeShape oldSpell,tailForm after v b U ng ns afterShape newSpell,pair_shift,tailC,tailKey]
  refine ⟨head before T,tail before a T,?_,?_⟩
  · rw [band0];exact oldParts
  · rw [H,F,band1];exact newParts

private theorem before_offsets (n a : ℕ) : (offsets n a).Pairwise (·<·) := by
  let f:=min n (a+1)
  let l:=min (n-f) (a+1)
  change (List.range f++(List.range l).map (n-l+·)).Pairwise (·<·)
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_lt_range,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun h=>Nat.add_lt_add_left h _)
  · intro j jj q qq
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp qq
    have jv:=List.mem_range.mp jj
    have lv : l≤n-f := Nat.min_le_left .. 
    omega

private theorem sum_app (p q : Rows) : rowVolume (p++q)=rowVolume p+rowVolume q := by simp [rowVolume,weight]
private theorem sum_one (t : AnchorCatalog.Row) : rowVolume [t]=t.2*t.1.spell.length := by simp [rowVolume,weight,packed]

private theorem centers_strict (pre m : Rows) (a : ℕ) (pos : ∀ row∈m,0<row.1.spell.length) :
    (centersOf a pre m).Pairwise (·<·) ∧ ∀ j∈centersOf a pre m,rowVolume pre<j ∧ j≤rowVolume (pre++m) := by
  induction m generalizing pre with
  | nil=>simp [centersOf]
  | cons row rest ih=>
    have width:=pos row (by simp)
    let stage:=(offsets row.2 a).map (rawCenter pre row)
    let boundary:=rowVolume pre+row.2*row.1.spell.length
    have total : rowVolume (pre++[row])=boundary := by rw [sum_app,sum_one]
    obtain ⟨prior,interval⟩:=ih (pre++[row]) (fun x mem=>pos x (by simp [mem]))
    have middle (j : ℕ) (inside : j∈stage) : rowVolume pre<j ∧ j≤boundary := by
      obtain ⟨d,hd,rfl⟩:=List.mem_map.mp inside
      have v:=((offset_mem ..).mp hd).1
      have positive:=Nat.mul_pos (Nat.zero_lt_succ d) width
      have cap:=Nat.mul_le_mul_right row.1.spell.length (show d+1≤row.2 by omega)
      change rowVolume pre < rowVolume pre+(d+1)*row.1.spell.length ∧ rowVolume pre+(d+1)*row.1.spell.length ≤ rowVolume pre+row.2*row.1.spell.length
      exact ⟨Nat.lt_add_of_pos_right positive,Nat.add_le_add_left cap _⟩
    have within : stage.Pairwise (·<·) := by
      apply List.pairwise_map.mpr
      exact (before_offsets ..).imp (fun ord=>Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ ord) width) _)
    change (stage++centersOf a (pre++[row]) rest).Pairwise (·<·) ∧ _
    refine ⟨List.pairwise_append.mpr ⟨within,prior,?_⟩,?_⟩
    · intro l hl r hr
      have a0:=(middle l hl).2
      have a1:=(interval r hr).1
      omega
    · intro j hj
      change j∈stage++centersOf a (pre++[row]) rest at hj
      have whole : rowVolume (pre++row::rest)=boundary+rowVolume rest := by
        rw [show pre++row::rest=(pre++[row])++rest by simp [List.append_assoc],sum_app,total]
      rcases List.mem_append.mp hj with near|far
      · obtain ⟨lo,hi⟩:=middle j near
        rw [whole];omega
      · obtain ⟨lo,hi⟩:=interval j far
        rw [sum_app,total] at hi
        rw [whole]
        dsimp [boundary] at total
        omega

private theorem snapshot_sorted (t : RowSeq) (word : List ℕ) (s : W) (a r : ℕ) (ready : Sound operations t)
    (source : flatten t=(parseRuns s).map packed) (positive : ∀ g∈parseRuns s,0<g.1.spell.length) :
    ((snapshot t word a r).map Prod.fst).Pairwise (·<·) := by
  let rows:=parseRuns s
  have observed:=physical_centers t s rows [] [] a r ready source (by simp [rows])
  have total:=total_raw t ready rows source
  have order:=(centers_strict [] rows a positive).1
  change (collect t a r rows.length 0).1.map Span.center=centersOf a [] rows at observed
  simpa only [snapshot,total,List.map_map,render,Function.comp_def,observed] using order

set_option maxHeartbeats 1000000 in
theorem solution (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let full:=layers++[(.runs,runTree)]
    let result:=step full o tree width alpha reach
    let pivot:=(AnchorPatchCoordinates.origin tree result.patch.start).1
    let edits:=motion o pivot
    ∃ head tail : List Located,
      snapshot tree T alpha reach=head++result.removed.map (render T)++tail ∧
      snapshot result.tree (o.apply T) alpha reach=head.map (drift edits)++result.inserted.map (render (o.apply T))++tail.map (drift edits) ∧
      ((snapshot tree T alpha reach).map Prod.fst).Pairwise (·<·) ∧
      ((snapshot result.tree (o.apply T) alpha reach).map Prod.fst).Pairwise (·<·) := by
  intro full result pivot edits
  let passes:=layers.map Prod.fst
  let u:=topLayer (T.map ParseSymbol.letter) passes
  let v:=topLayer ((o.apply T).map ParseSymbol.letter) passes
  have treeOk:= (measured_anchor_catalog_edit T o valid layers runTree live tree width alpha reach ok source widths).2.2
  have geometry:= (measured_anchor_position_transport T o valid layers runTree live tree width alpha reach ok source).1
  obtain ⟨p,a,b,s,ps,ac,bc,old,next,_,prefixMoves,suffixMoves⟩:=geometry
  have certified:=surgery u v T (o.apply T) p a b s tree result.tree alpha reach ok treeOk.1 source treeOk.2.1 old next
    ((top_spell _ _).trans (letters_spell T)) ((top_spell _ _).trans (letters_spell (o.apply T))) edits prefixMoves suffixMoves
  change p.length=result.patch.start at ps
  change a.length=result.patch.old.length at ac
  change b.length=result.patch.new.length at bc
  rw [ps,ac,bc] at certified
  obtain ⟨hd,tl,oldState,newState⟩:=certified
  have pos0:=top_positive _ passes (base_positive T)
  have pos1:=top_positive _ passes (base_positive (o.apply T))
  exact ⟨hd,tl,oldState,newState,snapshot_sorted tree T u alpha reach ok source (fun g h=>pos0 _ (vals u g h).2),
    snapshot_sorted result.tree (o.apply T) v alpha reach treeOk.1 treeOk.2.1 (fun g h=>pos1 _ (vals v g h).2)⟩
