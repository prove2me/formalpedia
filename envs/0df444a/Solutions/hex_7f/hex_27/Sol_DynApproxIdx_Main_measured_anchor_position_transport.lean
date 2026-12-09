-- Prove2me | solution 1 for DynApproxIdx.Main.measured_anchor_position_transport
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:37:47.355387+00:00
-- url     : https://prove2.me/submissions/283fb694-94e6-4671-ad2c-548b7e1a1e2e

import Definitions.hex_32.hex_9d.Def_DynApproxIdx_Main_MeasuredAnchorPositionTransport
import Theorems.hex_34.hex_97.Thm_DynApproxIdx_Main_frozen_anchor_coordinate_shifts
import Theorems.hex_40.hex_10.Thm_DynApproxIdx_Main_measured_recompression_edit
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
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


open DynApproxIdx.Main.MeasuredAnchorPositionTransport DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.IndexedFragmentKeys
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


private theorem initial_spec (layers : List Layer) (nonempty : layers≠[]) (T : List ℕ) (o : Op) (valid : o.Valid T)
    (live : represents layers (T.map ParseSymbol.letter)) :
    let p:=initial layers o
    applies p (T.map ParseSymbol.letter) ((o.apply T).map ParseSymbol.letter) ∧ p.old.length≤1 ∧ p.new.length≤1 := by
  cases o with
  | qry κ P => exact ⟨⟨[],T.map ParseSymbol.letter,rfl,rfl,rfl⟩,by simp [initial],by simp [initial]⟩
  | ins i x =>
    change i≤ T.length at valid
    refine ⟨⟨(T.take i).map ParseSymbol.letter,(T.drop i).map ParseSymbol.letter,by simp [initial,valid],by simp [initial],by simp [initial,Op.apply]⟩,by simp [initial],by simp [initial]⟩
  | del i =>
    change i<T.length at valid
    cases layers with
    | nil => exact False.elim (nonempty rfl)
    | cons h tail =>
      obtain ⟨f,t⟩:=h
      obtain ⟨g,seq,_⟩:=live
      have suf:=(measured_parse_fragment_endpoints f t g i).2.2.2.2.2.1
      have orig : (MeasuredParseEndpoints.get ((divide (MeasuredParseEndpoints.ops f) t i).2)).first.toList=[ParseSymbol.letter T[i]] := by
        rw [suf,seq]
        change (((T.map ParseSymbol.letter).drop i).head?).toList=_
        rw [←List.map_drop,List.drop_eq_getElem_cons valid,List.map_cons];rfl
      simp only [initial,orig,List.length_singleton,List.length_nil,le_refl,Nat.zero_le,and_true]
      refine ⟨(T.take i).map ParseSymbol.letter,(T.drop (i+1)).map ParseSymbol.letter,by simp [valid.le],?_,?_⟩
      · have eq := List.take_append_drop i T
        rw [List.drop_eq_getElem_cons valid] at eq
        simpa only [List.map_append,List.map_cons,List.singleton_append,List.append_assoc] using congrArg (List.map ParseSymbol.letter) eq.symm
      · simp [Op.apply,List.eraseIdx_eq_take_drop_succ]

private theorem append_top (u : W) (p q : List FragmentPass) : topLayer u (p++q)=topLayer (topLayer u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons f p ih => exact ih (f.apply u)

private theorem decoded (u : W) : (runLevel u).map SubstringFringeView.decode=parseRuns u := by
  simp [runLevel,List.map_map,Function.comp_def,SubstringFringeView.decode]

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


open DynApproxIdx.Main.FrozenAnchorCoordinates
private theorem rows_plus (a b : Rows) : rowVolume (a++b)=rowVolume a+rowVolume b := by simp [rowVolume,weight]
private theorem rows_child (x : AnchorCatalog.Row) (b : Rows) : rowVolume (x::b)=x.2*x.1.spell.length+rowVolume b := by simp [rowVolume,weight,packed]
private theorem top_positive (s : W) (ops : List FragmentPass) (good : positive s) : positive (topLayer s ops) := by
  induction ops generalizing s with
  | nil=>exact good
  | cons op ops ih=>exact ih (op.apply s) (keep_positive op s good)
private theorem base_positive (T : List ℕ) : positive (T.map ParseSymbol.letter) := by
  intro x hx;obtain ⟨l,_,rfl⟩:=List.mem_map.mp hx;simp [ParseSymbol.spell]

private theorem left_unchanged (o : Op) (pivot x : ℕ) (h : x≤pivot) : moved (motion o pivot) x=x := by
  cases o <;> simp [moved,motion,FrozenAnchorCoordinates.translate,not_lt.mpr h]
private theorem right_changed (T : List ℕ) (o : Op) (ok : o.Valid T) (p a b s x : ℕ) (positive : 0<x)
    (old : T.length=p+a+s) (new : (o.apply T).length=p+b+s) :
    moved (motion o p) (p+a+x)=p+b+x := by
  have above : p<p+a+x := by omega
  cases o with
  | qry κ P => simp only [Op.apply] at new;simp [moved,motion];omega
  | ins i c =>
    change i≤T.length at ok
    have length : (Op.apply (.ins i c) T).length=T.length+1 := by simp [Op.apply];omega
    simp [moved,motion,FrozenAnchorCoordinates.translate,above];omega
  | del i =>
    change i<T.length at ok
    have length : (Op.apply (.del i) T).length=T.length-1 := by simp [Op.apply,List.length_eraseIdx,ok]
    simp [moved,motion,FrozenAnchorCoordinates.translate,above];omega

private theorem ordered_coords (off : ℕ) (gs : List Gap) :
    (∀ x∈observed off gs,off≤x.1) ∧ (observed off gs).Pairwise (fun a b=>a.1≤b.1) := by
  induction gs generalizing off with
  | nil => simp [observed]
  | cons g gs ih =>
    obtain ⟨base,sort⟩:=ih (off+g.delta)
    constructor
    · intro x mem
      change x∈(off+g.delta,g.alive)::observed (off+g.delta) gs at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · simp
      · have :=base _ tail;omega
    · exact List.pairwise_cons.mpr ⟨base,sort⟩

private theorem same_gaps (off : ℕ) (xs : List Gap) : distances off (observed off xs)=xs := by
  induction xs generalizing off with
  | nil=>rfl
  | cons g gs ih=>cases g with | mk a b=>simp [observed,distances,ih]

set_option maxHeartbeats 1000000 in
theorem solution (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound IndexedAnchorRows.operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed) :
    let full:=layers++[(.runs,runTree)]
    let passes:=layers.map Prod.fst
    let u:=topLayer (T.map ParseSymbol.letter) passes
    let v:=topLayer ((o.apply T).map ParseSymbol.letter) passes
    let result:=step full o tree width alpha reach
    let pivot:=(AnchorPatchCoordinates.origin tree result.patch.start).1
    let edits:=motion o pivot
    (∃ pre old new tail : Rows, pre.length=result.patch.start ∧ old.length=result.patch.old.length ∧ new.length=result.patch.new.length ∧
      parseRuns u=pre++old++tail ∧ parseRuns v=pre++new++tail ∧ pivot=rowVolume pre ∧
      (∀ a row b, pre=a++row::b → ∀ j<row.2, moved edits (rawCenter a row j)=rawCenter a row j) ∧
      (∀ a row b, tail=a++row::b → ∀ j<row.2,
        moved edits (rawCenter (pre++old++a) row j)=rawCenter (pre++new++a) row j)) ∧
    ∀ frozen : Store, Sound FrozenAnchorCoordinates.operations frozen →
      let old:=observed 0 (flatten frozen)
      let z:=shifts frozen edits
      Sound FrozenAnchorCoordinates.operations z.1 ∧ z.2≤levels frozen+1 ∧
      ∀ id (valid : id<old.length), (FrozenAnchorCoordinates.read z.1 id).1=(moved edits old[id].1,old[id].2) ∧
        (FrozenAnchorCoordinates.read z.1 id).2=levels frozen+1 := by
  intro full passes u v result pivot edits
  let p:=initial full o
  let q:=(update full p).2
  obtain ⟨ap,_,_⟩:=initial_spec full (by simp [full]) T o valid live
  have good:=measured_recompression_edit full (T.map ParseSymbol.letter) ((o.apply T).map ParseSymbol.letter) p live ap
  have patch:=good.2.2.1
  have order : full.map Prod.fst=passes++[.runs] := by simp [full,passes]
  rw [order,append_top,append_top] at patch
  change applies q (runLevel u) (runLevel v) at patch
  obtain ⟨a,b,position,s0,s1⟩:=patch
  let pre:=a.map SubstringFringeView.decode
  let tail:=b.map SubstringFringeView.decode
  let old:=q.old.map SubstringFringeView.decode
  let new:=q.new.map SubstringFringeView.decode
  have prev : parseRuns u=pre++old++tail := by simpa only [decoded,List.map_append] using congrArg (List.map SubstringFringeView.decode) s0
  have next : parseRuns v=pre++new++tail := by simpa only [decoded,List.map_append] using congrArg (List.map SubstringFringeView.decode) s1
  have pos : pre.length=q.start := by simpa [pre] using position
  have cutoff:= (raw_origin tree ok (parseRuns u) source q.start).1
  change pivot=vol (expand ((parseRuns u).take q.start)) at cutoff
  rw [←pos,prev,List.append_assoc,List.take_left] at cutoff
  have physical : pivot=rowVolume pre := cutoff.trans (weight_map pre).symm
  have oldSpell : fragmentSpelling u=T := (top_spell _ _).trans (letters_spell T)
  have newSpell : fragmentSpelling v=o.apply T := (top_spell _ _).trans (letters_spell (o.apply T))
  have mass0 : T.length=rowVolume pre+rowVolume old+rowVolume tail := by
    rw [←rows_plus,←rows_plus,←prev,←oldSpell,show rowVolume (parseRuns u)=vol (expand (parseRuns u)) from weight_map _,(table_rows u).1]
  have mass1 : (o.apply T).length=rowVolume pre+rowVolume new+rowVolume tail := by
    rw [←rows_plus,←rows_plus,←next,←newSpell,show rowVolume (parseRuns v)=vol (expand (parseRuns v)) from weight_map _,(table_rows v).1]
  constructor
  · refine ⟨pre,old,new,tail,pos,by simp [old,q,result,step,p],by simp [new,q,result,step,p],prev,next,physical,?_,?_⟩
    · intro ls row rs eq j inside
      apply left_unchanged
      rw [physical,eq,rows_plus,rows_child]
      unfold rawCenter
      have jn:=Nat.mul_le_mul_right row.1.spell.length (show j+1≤row.2 by omega)
      omega
    · intro ls row rs eq j _
      have inrow : row∈parseRuns u := by rw [prev,eq];simp
      have symbol:= (vals u row inrow).2
      have widthPos:=top_positive _ passes (base_positive T) row.1 symbol
      have positive : 0<rowVolume ls+(j+1)*row.1.spell.length := by positivity
      change moved (motion o pivot) _=_
      rw [physical,rawCenter,rawCenter,rows_plus,rows_plus,rows_plus,rows_plus]
      simpa only [Nat.add_assoc] using right_changed T o valid (rowVolume pre) (rowVolume old) (rowVolume new) (rowVolume tail)
        (rowVolume ls+(j+1)*row.1.spell.length) positive mass0 mass1
  · intro frozen ready
    let xs:=observed 0 (flatten frozen)
    obtain ⟨s,_,_,charge,_,lookup⟩:=frozen_anchor_coordinate_shifts frozen ready xs (ordered_coords ..).2
      (same_gaps 0 (flatten frozen)).symm edits
    refine ⟨s,?_,lookup⟩
    have short : edits.length≤1 := by cases o <;> simp [edits,motion]
    exact charge.trans (by simpa using Nat.mul_le_mul_right (levels frozen+1) short)
