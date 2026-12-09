-- Prove2me | solution 1 for DynApproxIdx.Main.frozen_anchor_rectangle_records
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:42:58.635006+00:00
-- url     : https://prove2.me/submissions/76fd2048-341f-4e82-99be-3bd6a48e57cf

import Definitions.hex_05.hex_fd.Def_DynApproxIdx_Main_FrozenAnchorRectangleQuery
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_58.hex_fa.Thm_DynApproxIdx_Main_indexed_two_sided_edit_nesting
import Theorems.hex_84.hex_e1.Thm_DynApproxIdx_Main_indexed_two_sided_hamming_nesting
import Theorems.hex_34.hex_97.Thm_DynApproxIdx_Main_frozen_anchor_coordinate_shifts

open DynApproxIdx.Main DynApproxIdx.Main.AnchorRect DynApproxIdx.Main.AnchorCatalog PMEdits.Main

namespace Token
private abbrev W := List ParseSymbol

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


private theorem ends_spec (s : W) (i : ℕ) :
    i∈layerRunEnds s ↔ i < s.length ∧ s[i]?≠s[i+1]? := by
  induction s generalizing i with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have zero : 0∉(layerRunEnds xs).map (1+·) := by simp
    cases i with
    | zero =>
      by_cases q : xs.head?=some x
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?]
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?,Ne.symm q]
    | succ i =>
      have mem : i+1∈(layerRunEnds xs).map (1+·) ↔ i∈layerRunEnds xs := by
        constructor
        · intro h
          obtain ⟨t,tin,eq⟩ := List.mem_map.mp h
          have et : t=i := by omega
          exact et ▸ tin
        · intro h; exact List.mem_map.mpr ⟨i,h,by omega⟩
      by_cases q : xs.head?=some x <;> simp [layerRunEnds,q,mem,ih]

private theorem rank_split (s : W) (i j : ℕ) (le : i ≤ j) :
    tokenRunRank s j=tokenRunRank s i+(tokenRunChanges s i j).card := by
  have join : tokenRunChanges s 0 j=tokenRunChanges s 0 i ∪ tokenRunChanges s i j := by
    ext x
    by_cases edge : x∈(layerRunEnds s).toFinset <;> simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_union,Finset.mem_Ico,edge,Nat.zero_le,true_and,false_and,or_self]; omega
  have disj : Disjoint (tokenRunChanges s 0 i) (tokenRunChanges s i j) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_Ico] at h g;omega
  rw [tokenRunRank,join,Finset.card_union_of_disjoint disj];rfl

private theorem rank_mono (s : W) {i j : ℕ} (le : i ≤ j) : tokenRunRank s i ≤ tokenRunRank s j := by
  rw [rank_split s i j le];omega

private theorem rank_real {s : W} {i : ℕ} (real : i<s.length) : tokenRunRank s i < tokenRunRank s s.length := by
  let last:=s.length-1
  have endok : last<s.length := by dsimp [last];omega
  have edge : last∈layerRunEnds s := (ends_spec _ _).mpr ⟨endok,by rw [List.getElem?_eq_getElem endok,List.getElem?_eq_none_iff.mpr (by dsimp [last];omega)];simp⟩
  have mem : last∈tokenRunChanges s i s.length := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr edge,Finset.mem_Ico.mpr ⟨by dsimp [last];omega,endok⟩⟩
  have h := Finset.card_pos.mpr ⟨last,mem⟩
  rw [rank_split s i _ real.le];omega

private theorem begin_limit (s : W) (r : ℕ) : tokenRunBegin s r ≤ s.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])

private theorem before {s : W} {i : ℕ} (h : i<s.length) (r : ℕ) :
    i<tokenRunBegin s r ↔ tokenRunRank s i<r := by
  let U:=(Finset.range s.length).filter (fun j => tokenRunRank s j<r)
  change i<U.card ↔ _
  constructor
  · intro l
    by_contra miss
    have sub : U ⊆ Finset.range i := by
      intro j jm
      obtain ⟨_,jr⟩ := Finset.mem_filter.mp jm
      apply Finset.mem_range.mpr
      by_contra no
      have m := rank_mono s (show i≤j by omega)
      omega
    have card := Finset.card_le_card sub
    rw [Finset.card_range] at card;omega
  · intro low
    have sub : Finset.range (i+1) ⊆ U := by
      intro j jm
      have le : j ≤ i := by have a:=Finset.mem_range.mp jm;omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(rank_mono s le).trans_lt low⟩
    have card := Finset.card_le_card sub
    rwa [Finset.card_range] at card

private theorem limit_total (s : W) (r : ℕ) :
    tokenRunBegin s (min (tokenRunRank s s.length) r)=tokenRunBegin s r := by
  unfold tokenRunBegin
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  constructor
  · tauto
  · rintro ⟨hi,lt⟩;exact ⟨hi,rank_real hi,lt⟩

private theorem limits (s : W) (i radius : ℕ) (valid : i<s.length) :
    localRunLeft s i radius=tokenRunBegin s (tokenRunRank s i-radius) ∧
    localRunRight s i radius+1=tokenRunBegin s (min (tokenRunRank s s.length) (tokenRunRank s i+radius+1)) := by
  let q:=tokenRunBegin s (tokenRunRank s i-radius)
  let m:=tokenRunBegin s (tokenRunRank s i+radius+1)
  have qi : q ≤ i := by
    by_contra! h
    have low := (before valid _).mp h
    omega
  have qb : tokenRunRank s i-radius ≤ tokenRunRank s q := by
    by_contra! h
    have impossible := (before (s:=s) (i:=q) (by omega) _).mpr h
    change q<q at impossible
    omega
  have qcap : (tokenRunChanges s q i).card ≤ radius := by have gap := rank_split s q i qi;omega
  let L:=(Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ radius)
  have qin : q∈L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,qi⟩,qcap⟩
  let lo:=localRunLeft s i radius
  have chosenL : lo∈L := Finset.min'_mem L ⟨_,qin⟩
  have left : lo ≤ q := Finset.min'_le L _ qin
  obtain ⟨loRange,loCap⟩ := Finset.mem_filter.mp chosenL
  have loi := (Finset.mem_Icc.mp loRange).2
  have leftEq : lo=q := by
    by_contra h
    have low := (before (s:=s) (i:=lo) (by omega) (tokenRunRank s i-radius)).mp (by change lo<q;omega)
    have gap := rank_split s lo i loi
    omega
  have im : i < m := (before valid _).mpr (by omega)
  have mlast : m ≤ s.length := begin_limit _ _
  have low : tokenRunRank s (m-1)<tokenRunRank s i+radius+1 := (before (s:=s) (i:=m-1) (by omega) _).mp (by change m-1 < m;omega)
  have lastcap : (tokenRunChanges s i (m-1)).card ≤ radius := by have gap:=rank_split s i (m-1) (by omega);omega
  let U:=(Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ radius)
  have rin : m-1∈U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,lastcap⟩
  let hi:=localRunRight s i radius
  have high : m-1 ≤ hi := Finset.le_max' U _ rin
  have chosenR : hi∈U := Finset.max'_mem U ⟨_,rin⟩
  obtain ⟨hiRange,hiCap⟩ := Finset.mem_filter.mp chosenR
  obtain ⟨ihi,edge⟩ := Finset.mem_Icc.mp hiRange
  have fit : hi<s.length := by omega
  have gap := rank_split s i hi ihi
  have cap : hi < m := (before fit _).mpr (by omega)
  exact ⟨leftEq,by rw [limit_total];change hi+1=m;omega⟩

private theorem sorted_ends (s : W) : (layerRunEnds s).Pairwise (· < ·) := by
  induction s with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have inc : ((layerRunEnds xs).map (1+·)).Pairwise (· < ·) := by
      simpa only [List.pairwise_map,Nat.add_lt_add_iff_left] using ih
    rw [layerRunEnds]
    split
    · exact inc
    · apply List.pairwise_cons.mpr
      refine ⟨?_,inc⟩
      intro i im
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
      omega


private theorem all_ends (s : W) : tokenRunRank s s.length=(layerRunEnds s).length := by
  have sub : (layerRunEnds s).toFinset ⊆ Finset.Ico 0 s.length := by
    intro i hit
    exact Finset.mem_Ico.mpr ⟨by omega,((ends_spec _ _).mp (List.mem_toFinset.mp hit)).1⟩
  have no : (layerRunEnds s).Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  simp only [tokenRunRank,tokenRunChanges,Finset.inter_eq_left.mpr sub,List.toFinset_card_of_nodup no]


private theorem at_end (s : W) (j : ℕ) (valid : j<(layerRunEnds s).length) :
    tokenRunBegin s (j+1)=(layerRunEnds s)[j]+1 := by
  let L:=layerRunEnds s
  let e:=L[j]
  have sorted := List.pairwise_iff_getElem.mp (sorted_ends s)
  have no : L.Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  have eq : L.toFinset ∩ Finset.Ico 0 (e+1)=(L.take (j+1)).toFinset := by
    ext z
    constructor
    · intro old
      obtain ⟨zm,zh⟩ := Finset.mem_inter.mp old
      have hi := (Finset.mem_Ico.mp zh).2
      obtain ⟨i,iv,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp zm)
      have inJ : i ≤ j := by
        by_contra h
        have rev := sorted j i valid iv (by omega)
        change e < L[i] at rev
        omega
      have inside : i<(L.take (j+1)).length := by simp;omega
      exact List.mem_toFinset.mpr (by simpa only [List.getElem_take] using List.getElem_mem (l:=L.take (j+1)) inside)
    · intro item
      obtain ⟨i,iv,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp item)
      have il : i<L.length := by simpa only [List.length_take] using (show i<L.length from by simp at iv;omega)
      have ij : i ≤ j := by simp at iv;omega
      have zval : L[i]=z := by simpa only [List.getElem_take] using eq
      refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (zval ▸ List.getElem_mem il),Finset.mem_Ico.mpr ⟨by omega,?_⟩⟩
      rcases ij.eq_or_lt with rfl|lt
      · change z<L[i]+1;omega
      · have less := sorted i j il valid lt
        change L[i]<e at less
        omega
  have rankE : tokenRunRank s (e+1)=j+1 := by
    change (L.toFinset ∩ Finset.Ico 0 (e+1)).card=_
    rw [eq,List.toFinset_card_of_nodup no.take,List.length_take]
    exact Nat.min_eq_left (show j+1 ≤ L.length from valid)
  have live : e<s.length := ((ends_spec _ _).mp (List.getElem_mem valid)).1
  have result : (Finset.range s.length).filter (fun i => tokenRunRank s i<j+1)=Finset.range (e+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨_,ri⟩
      by_contra h
      have m := rank_mono s (show e+1 ≤ i by omega)
      omega
    · intro ie
      have h : e∈tokenRunChanges s i (e+1) := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem valid),Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have diff := Finset.card_pos.mpr ⟨_,h⟩
      have gap := rank_split s i (e+1) ie.le
      exact ⟨by omega,by omega⟩
  rw [tokenRunBegin,result,Finset.card_range]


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


private theorem stops_len (l : Rows) (o : ℕ) : (stops o l).length=l.length := by
  induction l generalizing o with
  | nil => rfl
  | cons x xs ih => simp [stops,ih]


private theorem total_rows (s : W) : tokenRunRank s s.length=(parseRuns s).length := by
  have eq := congrArg List.length (table_rows s).2.1
  simpa only [all_ends,List.length_map,stops_len] using eq


private theorem get_stop (l : Rows) (o j : ℕ) (h : j<l.length) :
    (stops o l)[j]'(by simpa [stops_len] using h)=o+(expand (l.take (j+1))).length := by
  induction l generalizing o j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => simp [stops,expand]
    | succ j =>
      have valid : j<xs.length := by simpa using h
      simpa only [stops,List.getElem_cons_succ,List.take_succ_cons,expand,List.flatMap_cons,
        List.length_append,List.length_replicate,Nat.add_assoc] using ih (o+x.2) j valid


private theorem begins (s : W) (r : ℕ) : tokenRunBegin s r=(expand ((parseRuns s).take r)).length := by
  cases r with
  | zero => simp [tokenRunBegin,expand]
  | succ j =>
    by_cases h : j<(parseRuns s).length
    · have h' : j<(layerRunEnds s).length := by simpa [←all_ends,total_rows] using h
      have eq := congrArg (fun (l : List ℕ) => l[j]?) (table_rows s).2.1
      rw [List.getElem?_map,List.getElem?_eq_getElem h',List.getElem?_eq_getElem (by rw [stops_len];exact h),get_stop _ _ _ h,Nat.zero_add] at eq
      rw [at_end s j h'];exact Option.some.inj eq
    · have bound : (parseRuns s).length≤j+1 := by omega
      rw [List.take_of_length_le bound,(table_rows s).1]
      apply le_antisymm (begin_limit ..)
      have eq : (Finset.range s.length).filter (fun i => tokenRunRank s i<j+1)=Finset.range s.length := by
        apply Finset.filter_eq_self.mpr
        intro i mem
        exact (rank_real (Finset.mem_range.mp mem)).trans_le (by rw [total_rows];exact bound)
      rw [tokenRunBegin,eq,Finset.card_range]


private theorem row_at (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    let l:=(expand pre).length
    let i:=l+j
    let q:=pre.length
    i<s.length ∧ tokenRunBegin s q=l ∧ tokenRunBegin s (q+1)=l+n ∧ tokenRunRank s i=q ∧ s[i]?=some x := by
  let l:=(expand pre).length
  have data := (table_rows s).1.symm
  rw [row] at data
  have shape : s=expand pre ++ List.replicate n x ++ expand post := by simpa [expand,List.append_assoc] using data
  have real : l+j<s.length := by rw [shape];simp [l];omega
  have left : tokenRunBegin s pre.length=l := by rw [begins,row,List.take_left]
  have right : tokenRunBegin s (pre.length+1)=l+n := by
    rw [begins,row,List.take_length_add_append]
    simp [expand,l]
  have high := (before real (pre.length+1)).mp (by rw [right];omega)
  have low : pre.length ≤ tokenRunRank s (l+j) := by
    by_contra! less
    have contra := (before real _).mpr less
    rw [left] at contra;omega
  refine ⟨real,left,right,Nat.le_antisymm (Nat.le_of_lt_succ high) low,?_⟩
  change s[l+j]?=some x
  rw [shape,List.append_assoc,List.getElem?_append_right (by omega : (expand pre).length≤l+j),show l+j-(expand pre).length=j by dsimp [l];omega,List.getElem?_append_left (by simpa using h)]
  simp [h]


private theorem at_rank_edge (s : W) {q : ℕ} (h : 0<q) (bound : q≤(parseRuns s).length) :
    0<tokenRunBegin s q ∧ tokenRunBegin s q-1∈layerRunEnds s := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have size : (layerRunEnds s).length=(parseRuns s).length := by rw [←all_ends,total_rows]
  have ok : z<(layerRunEnds s).length := by omega
  rw [at_end s z ok,Nat.add_sub_cancel]
  exact ⟨by omega,List.getElem_mem ok⟩


private theorem anchored_offset (s : W) (pre post : Rows) (x : ParseSymbol) (n j radius : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    RunBoundaryAnchor s ((expand pre).length+j) radius ↔ j∈offsets n radius := by
  let l:=(expand pre).length
  let i:=l+j
  let q:=pre.length
  have ⟨real,lbound,rbound,_,sym⟩ := row_at s pre post x n j row h
  change i<s.length at real
  change tokenRunBegin s q=l at lbound
  change tokenRunBegin s (q+1)=l+n at rbound
  change s[i]?=some x at sym
  have valid : q+1≤(parseRuns s).length := by rw [row];simp [q]
  have lb : l=0 ∨ s[l-1]?≠s[l]? := by
    by_cases q0 : q=0
    · left; rw [←lbound,q0];simp [tokenRunBegin]
    · right
      have ⟨_,edge⟩ := at_rank_edge s (by omega : 0<q) (by omega)
      rw [lbound] at edge
      obtain ⟨_,ne⟩ := (ends_spec ..).mp edge
      have lp := (at_rank_edge s (by omega : 0<q) (by omega)).1
      rw [lbound] at lp
      simpa only [show l-1+1=l by omega] using ne
  obtain ⟨_,edge⟩ := at_rank_edge s (Nat.zero_lt_succ q) valid
  rw [rbound] at edge
  have ⟨_,ne⟩ := (ends_spec ..).mp edge
  have within (z : ℕ) (lz : l≤z) (uz : z<l+n) : s[z]?=some x := by
    have le := (row_at s pre post x n (z-l) row (by omega)).2.2.2.2
    simpa only [show (expand pre).length+(z-l)=z by change l+(z-l)=z;omega] using le
  have ix : i=l+j := rfl
  change (NearRunStart s i radius ∨ NearRunEnd s i radius) ↔ _
  rw [offset_mem]
  constructor
  · rintro (⟨a,ai,near,_,front,uniform⟩|⟨e,ie,near,et,uniform⟩)
    · have eq : a=l := by
        by_contra miss
        rcases lt_or_gt_of_ne miss with left|right
        · rcases lb with z|diff
          · omega
          · exact diff ((uniform (l-1) (by omega) (by omega)).trans (uniform l (by omega) (by omega)).symm)
        · rcases front with z|diff
          · omega
          · exact diff ((within (a-1) (by omega) (by omega)).trans (within a (by omega) (by omega)).symm)
      exact ⟨h,Or.inl (by omega)⟩
    · have eq : e=l+n-1 := by
        by_contra miss
        rcases lt_or_gt_of_ne miss with left|right
        · have diff := ((ends_spec ..).mp et).2
          exact diff ((within e (by omega) (by omega)).trans (within (e+1) (by omega) (by omega)).symm)
        · exact ne ((uniform (l+n-1) (by omega) (by omega)).trans (uniform (l+n-1+1) (by omega) (by omega)).symm)
      exact ⟨h,Or.inr (by omega)⟩
  · rintro ⟨_,near|near⟩
    · left
      exact ⟨l,by omega,by omega,by rw [within l le_rfl (by omega)];simp,lb,
        fun z lz zi => (within z lz (by omega)).trans sym.symm⟩
    · right
      exact ⟨l+n-1,by omega,by omega,edge,fun z iz ze => (within z (by omega) (by omega)).trans sym.symm⟩


private theorem raw_slice (s A B C : W) (shape : s=A++B++C) (lo hi : ℕ)
    (low : lo=A.length) (up : hi=(A++B).length) :
    frag (fragmentSpelling s) (fragmentSpelling (s.take lo)).length
      (fragmentSpelling (s.take hi)).length=fragmentSpelling B := by
  subst s lo hi
  rw [List.take_left, List.append_assoc,List.take_left]
  simp only [fragmentSpelling,List.flatMap_append,List.length_append,frag,Nat.add_sub_cancel_left,
    List.drop_left,List.take_left]


private theorem row_words (s : W) (pre post : Rows) (x : ParseSymbol) (n j reach : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    runAnchorWords s ((expand pre).length+j) reach =
      (fragmentSpelling (expand (takeLast pre reach)++List.replicate (j+1) x),
       fragmentSpelling (List.replicate (n-(j+1)) x++expand (post.take reach))) := by
  let i:=(expand pre).length+j
  let A:=expand (pre.take (pre.length-reach))
  let B:=expand (takeLast pre reach)
  let C:=List.replicate (j+1) x
  let D:=List.replicate (n-(j+1)) x
  let E:=expand (post.take reach)
  let F:=expand (post.drop reach)
  have pl : expand pre=A++B := by
    have parts := congrArg expand (List.take_append_drop (pre.length-reach) pre)
    simp only [A,B,takeLast,List.take_reverse,List.reverse_reverse,expand,List.flatMap_append] at *
    exact parts.symm
  have ps : expand post=E++F := by
    have parts := congrArg expand (List.take_append_drop reach post)
    simpa only [E,F,expand,List.flatMap_append] using parts.symm
  have mid : List.replicate n x=C++D := by simp [C,D,show j+1+(n-(j+1))=n by omega]
  have sp := (table_rows s).1.symm
  rw [row] at sp
  have base : s=expand pre ++ List.replicate n x ++ expand post := by simpa [expand,List.append_assoc] using sp
  obtain ⟨real,_,_,rank,_⟩ := row_at s pre post x n j row h
  change tokenRunRank s i=pre.length at rank
  obtain ⟨L,R⟩ := limits s i reach real
  rw [rank,begins,row,List.take_append_of_le_length (by omega)] at L
  change localRunLeft s i reach=A.length at L
  rw [limit_total,rank,show pre.length+reach+1=pre.length+(reach+1) by omega,begins,row,List.take_length_add_append,List.take_succ_cons] at R
  change localRunRight s i reach+1=(expand (pre++(x,n)::post.take reach)).length at R
  have endR : localRunRight s i reach+1=(expand pre++List.replicate n x++E).length := by simpa [E,expand,List.append_assoc] using R
  have center : i+1=(A++(B++C)).length := by
    have vol := congrArg List.length pl
    simp only [List.length_append] at vol
    simp [C,i];omega
  have expanded : s=A++B++C++D++E++F := by rw [base,pl,mid,ps];simp only [List.append_assoc]
  have left := raw_slice s A (B++C) (D++E++F) (by simpa only [List.append_assoc] using expanded) _ _ L center
  have right := raw_slice s (A++(B++C)) (D++E) F (by simpa only [List.append_assoc] using expanded) _ _ center
    (by simpa only [pl,mid,List.length_append,Nat.add_assoc] using endR)
  exact Prod.ext left right


private theorem covers_tokens (s : W) (i : ℕ) (valid : i<s.length) :
    ∃ (pre post : Rows) (x : ParseSymbol) (n j : ℕ),
      parseRuns s=pre++(x,n)::post ∧ j<n ∧ i=(expand pre).length+j ∧ pre.length=tokenRunRank s i := by
  let rows:=parseRuns s
  let q:=tokenRunRank s i
  have fit : q<rows.length := by simpa [rows,←total_rows] using rank_real valid
  let pre:=rows.take q
  let post:=rows.drop (q+1)
  have plen : pre.length=q := List.length_take_of_le fit.le
  let row:=rows[q]
  have whole : rows=pre++row::post := by
    have z := List.take_append_drop q rows
    rw [List.drop_eq_getElem_cons fit] at z
    exact z.symm
  have left : tokenRunBegin s q ≤ i := by
    by_contra! h
    exact (Nat.lt_irrefl q) ((before valid q).mp h)
  have right : i<tokenRunBegin s (q+1) := (before valid _).mpr (Nat.lt_succ_self q)
  rw [begins] at left right
  change (expand pre).length ≤ i at left
  have after : (parseRuns s).take (q+1)=pre++[row] := by simp [pre,row,rows,List.take_append_getElem]
  rw [after] at right
  have len : (expand (pre++[row])).length=(expand pre).length+row.2 := by simp [expand]
  rw [len] at right
  exact ⟨pre,post,row.1,row.2,i-(expand pre).length,whole,by omega,by omega,plen⟩


end Token

open DynApproxIdx.Main.ClippedAnchor DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.AnchorPatchCoordinates DynApproxIdx.Main.LocatedAnchorCatalog
private abbrev W:=List ParseSymbol

private abbrev vol (s : W):=(fragmentSpelling s).length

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


open DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.FrozenAnchorRectangleQuery
private abbrev Word := List ℕ
private abbrev hd (x y : Word) := HammingSumset729.Approximation.distance x y

private def prefixes (κ : QKind) (k : ℕ) (P L Q R : Word) :=
  ∃ x≤L.length, ∃ y≤R.length, pairMatch κ k P (L.take x) Q (R.take y)

private theorem rectangle_semantics (κ : QKind) (k : ℕ) (P : Word) (p t : W) (alpha reach slot id : ℕ) :
    id∈queryAt κ k P p t alpha reach slot ↔
      id∈ids t alpha ∧ prefixes κ k (P.take (splitAtSlot p alpha slot)).reverse (runAnchorWords t id reach).1.reverse
        (P.drop (splitAtSlot p alpha slot)) (runAnchorWords t id reach).2 := by
  let db:=ids t alpha
  let left:=fun i => (runAnchorWords t i reach).1.reverse
  let right:=fun i => (runAnchorWords t i reach).2
  let a:=(P.take (splitAtSlot p alpha slot)).reverse
  let b:=P.drop (splitAtSlot p alpha slot)
  have unique : db.Nodup := by
    classical
    exact Finset.nodup_toList _
  have la : a.length ≤ P.length := by simp [a]
  have lb : b.length ≤ P.length := by simp [b]
  have H (kind : QKind) (iskind : kind=.oneH ∨ kind=.allH) :
      id∈queryAt kind k P p t alpha reach slot ↔ id∈db ∧ prefixes kind k a (left id) b (right id) := by
    have spec := (indexed_two_sided_hamming_nesting db unique Set.univ left right P.length k a b la lb).1 id
    have equivalence : prefixes kind k a (left id) b (right id) ↔
        a.length ≤ (left id).length ∧ b.length ≤ (right id).length ∧
        hd a ((left id).take a.length)+hd b ((right id).take b.length) ≤ k := by
      constructor
      · rintro ⟨l,lf,r,rf,matched⟩
        have good : ((left id).take l).length=a.length ∧ ((right id).take r).length=b.length ∧
            hd a ((left id).take l)+hd b ((right id).take r) ≤ k := by rcases iskind with rfl|rfl <;> exact matched
        rw [List.length_take_of_le lf,List.length_take_of_le rf] at good
        obtain ⟨rfl,rfl,good⟩ := good
        exact ⟨lf,rf,good⟩
      · rintro ⟨l,r,good⟩
        refine ⟨a.length,l,b.length,r,?_⟩
        rcases iskind with rfl|rfl <;> exact ⟨List.length_take_of_le l,List.length_take_of_le r,good⟩
    rw [equivalence]
    rcases iskind with rfl|rfl <;> simpa only [queryAt,Set.mem_univ,true_and] using spec
  cases κ with
  | oneH => exact H _ (Or.inl rfl)
  | allH => exact H _ (Or.inr rfl)
  | oneE | allE =>
    have spec := (indexed_two_sided_edit_nesting db unique Set.univ left right P.length k a b la lb).1 id
    simpa only [queryAt,prefixes,pairMatch,Set.mem_univ,true_and] using spec


namespace Stable
open DynApproxIdx.Main.FrozenAnchorCoordinates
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

private theorem observed_length (x : ℕ) (g : List Gap) : (observed x g).length=g.length := by
  induction g generalizing x with
  | nil => rfl
  | cons g gs ih => simp [observed,ih]


end Stable

private theorem emit_token (t : W) (tree : RowSeq) (alpha reach : ℕ) (ok : Sound IndexedAnchorRows.operations tree)
    (source : flatten tree=(parseRuns t).map packed) (pre post : Rows) (row : Row) (shape : parseRuns t=pre++row::post) :
    ((emit tree pre.length alpha reach).1.map (render (fragmentSpelling t)))=
      (offsets row.2 alpha).map (fun d=>(rawBoundary t ((expand pre).length+d+1),d,runAnchorWords t ((expand pre).length+d) reach)) := by
  have within : pre.length<(parseRuns t).length := by simp [shape]
  have here : (parseRuns t)[pre.length]=row := by simp [shape]
  have reading:=(raw_read tree ok _ source pre.length within).1
  rw [here,shape,List.take_left] at reading
  have lo:=(raw_origin tree ok _ source (pre.length-reach)).1
  have hi:=(raw_origin tree ok _ source (pre.length+1+reach)).1
  simp only [emit,reading,packed,List.map_map]
  apply List.map_congr_left
  intro j inside
  have fit:=((offset_mem ..).mp inside).1
  have c:=raw_center t pre post row.1 row.2 j shape fit
  have sides:=row_ends t pre post row.1 row.2 j reach shape fit
  have dict:=Token.row_words t pre post row.1 row.2 j reach shape fit
  apply Prod.ext
  · exact c.symm
  · apply Prod.ext
    · rfl
    · change (frag (fragmentSpelling t) _ _,frag (fragmentSpelling t) _ _)=_
      rw [lo,hi];exact sides.trans dict.symm

private theorem row_member (tree : RowSeq) (A R : ℕ) (w : List ℕ) (x : Located) (n i : ℕ) :
    x∈(collect tree A R n i).1.map (render w) ↔
      ∃ q, i≤q ∧ q < i+n ∧ x∈(emit tree q A R).1.map (render w) := by
  induction n generalizing i with
  | zero=>simp [collect];omega
  | succ n ih=>
    simp only [collect,List.map_append,List.mem_append,ih]
    constructor
    · rintro (now|⟨q,lower,upper,h⟩)
      · exact ⟨i,le_rfl,by omega,now⟩
      · exact ⟨q,by omega,by omega,h⟩
    · rintro ⟨q,lower,upper,h⟩
      by_cases eq:q=i
      · left;simpa only [eq] using h
      · right;exact ⟨q,by omega,by omega,h⟩

private theorem exact_catalog (t : W) (tree : RowSeq) (alpha reach : ℕ) (ok : Sound IndexedAnchorRows.operations tree)
    (source : flatten tree=(parseRuns t).map packed) (c : ℕ) (sides : List ℕ×List ℕ) :
    (∃ d,(c,d,sides)∈snapshot tree (fragmentSpelling t) alpha reach) ↔
    ∃ i∈ids t alpha,rawBoundary t (i+1)=c ∧ runAnchorWords t i reach=sides := by
  classical
  let rs:=parseRuns t
  have num:=total_raw tree ok rs source
  constructor
  · rintro ⟨d,h⟩
    change (c,d,sides)∈(collect tree alpha reach (counted tree) 0).1.map _ at h
    obtain ⟨q,_,upper,mem⟩:=(row_member ..).mp h
    have bound : q<rs.length := by simpa [num] using upper
    let pre:=rs.take q
    let post:=rs.drop (q+1)
    let row:=rs[q]
    have len : pre.length=q := List.length_take_of_le bound.le
    have shape : parseRuns t=pre++row::post := by
      change rs=rs.take q++rs[q]::rs.drop (q+1)
      rw [←List.drop_eq_getElem_cons bound,List.take_append_drop]
    rw [←len,emit_token t tree alpha reach ok source pre post row shape] at mem
    obtain ⟨j,near,record⟩:=List.mem_map.mp mem
    have valid:=((offset_mem ..).mp near).1
    let i:=(expand pre).length+j
    have hi:=(Token.row_at t pre post row.1 row.2 j shape valid).1
    have anch:=(Token.anchored_offset t pre post row.1 row.2 j alpha shape valid).mpr near
    have present : i∈ids t alpha := by simp [ids,i,hi,anch]
    exact ⟨i,present,congrArg Prod.fst record,congrArg (fun x : Located=>x.2.2) record⟩
  · rintro ⟨i,hit,rfl,rfl⟩
    have pair : i<t.length ∧ RunBoundaryAnchor t i alpha := by simpa [ids] using hit
    obtain ⟨pre,post,x,n,j,shape,fit,idx,_⟩:=Token.covers_tokens t i pair.1
    have off:=(Token.anchored_offset t pre post x n j alpha shape fit).mp (idx ▸ pair.2)
    refine ⟨j,(row_member ..).mpr ⟨pre.length,by omega,?_,?_⟩⟩
    · rw [num];simp [rs,shape]
    · rw [emit_token t tree alpha reach ok source pre post (x,n) shape]
      exact List.mem_map.mpr ⟨j,off,by rw [idx]⟩

private theorem active_idx {α : Type} (xs : List (ℕ×Bool)) (ys : List α) (x : ℕ) (a : α) :
    (x,a)∈active xs ys ↔ ∃ i : ℕ, xs[i]?=some (x,true) ∧ ys[i]?=some a := by
  induction xs generalizing ys with
  | nil=>simp [active]
  | cons v xs ih=>
    cases ys with
    | nil=>simp [active]
    | cons y ys=>
      obtain ⟨q,b⟩:=v
      cases b with
      | false=>
        change (x,a)∈active xs ys ↔ _
        rw [ih]
        constructor
        · rintro ⟨i,p,r⟩;exact ⟨i+1,p,r⟩
        · rintro ⟨i,p,r⟩;cases i with | zero=>simp at p | succ i=>exact ⟨i,p,r⟩
      | true=>
        simp only [active,List.mem_cons,ih]
        constructor
        · rintro (eq|⟨i,p,r⟩)
          · cases eq;exact ⟨0,rfl,rfl⟩
          · exact ⟨i+1,p,r⟩
        · rintro ⟨i,p,r⟩
          cases i with
          | zero=>simp at p r;left;cases p;cases r;rfl
          | succ i=>right;exact ⟨i,p,r⟩

private theorem stable_rows (b : Block) (r : Ready b) :
    FrozenAnchorCoordinates.levels b.positions≤Nat.clog 2 (b.table.size+1) ∧
    ∀ i (_h : i<b.table.size),
      (FrozenAnchorCoordinates.observed 0 (flatten b.positions))[i]?=some (FrozenAnchorCoordinates.read b.positions i).1 ∧
      (FrozenAnchorCoordinates.read b.positions i).2=FrozenAnchorCoordinates.levels b.positions+1 := by
  let xs:=FrozenAnchorCoordinates.observed 0 (flatten b.positions)
  have size : xs.length=b.table.size := (Stable.observed_length ..).trans r.2
  have saved : flatten b.positions=FrozenAnchorCoordinates.distances 0 xs := (Stable.same_gaps 0 _).symm
  obtain ⟨_,_,_,_,height,rows⟩:=frozen_anchor_coordinate_shifts b.positions r.1 xs (Stable.ordered_coords ..).2 saved []
  refine ⟨by rwa [size] at height,?_⟩
  intro i hi
  have h : i<xs.length := by omega
  obtain ⟨obs,time⟩:=rows i h
  have eq : (FrozenAnchorCoordinates.read b.positions i).1=xs[i] := by
    simpa only [FrozenAnchorCoordinates.shifts,FrozenAnchorCoordinates.moved,List.foldl_nil,Prod.mk.eta] using obs
  exact ⟨(List.getElem?_eq_getElem h).trans (congrArg some eq.symm),time⟩

private theorem block_lookup (texts : ℕ→List ℕ) (b : Block) (ready : Ready b) (x : ℕ) (a : Entry) :
    (x,a)∈view texts b ↔ ∃ i<b.table.size,
      (FrozenAnchorCoordinates.read b.positions i).1=(x,true) ∧ key texts b i=a := by
  rw [view,active_idx]
  constructor
  · rintro ⟨i,position,record⟩
    have bound0:=(List.getElem?_eq_some_iff.mp record).choose
    have bound : i<b.table.size := by simpa using bound0
    have state:=(stable_rows b ready).2 i bound
    have word : (b.table.toList.map (Ref.word texts))[i]?=some (key texts b i) := by simp [key,bound]
    exact ⟨i,bound,Option.some.inj (state.1.symm.trans position),Option.some.inj (word.symm.trans record)⟩
  · rintro ⟨i,bound,position,record⟩
    have readout:=(stable_rows b ready).2 i bound
    refine ⟨i,readout.1.trans (congrArg some position),?_⟩
    rw [←record];simp [key,bound]

private def meets (κ : QKind) (k : ℕ) (P : List ℕ) (cut : ℕ) (words : List ℕ×List ℕ) :=
  prefixes κ k (P.take cut).reverse words.1.reverse (P.drop cut) words.2

private theorem frozen_search (κ : QKind) (k : ℕ) (P : List ℕ) (cut : ℕ) (texts : ℕ→List ℕ) (block : Block) (i : ℕ) :
    i∈search κ k P cut texts block ↔ i<block.table.size ∧ (FrozenAnchorCoordinates.read block.positions i).1.2=true ∧
      meets κ k P cut (key texts block i).2 := by
  let db:=List.range block.table.size
  let left:=fun i=>(key texts block i).2.1.reverse
  let right:=fun i=>(key texts block i).2.2
  let a:=(P.take cut).reverse
  let b:=P.drop cut
  have unique : db.Nodup := List.nodup_range
  have la : a.length≤P.length := by simp [a]
  have lb : b.length≤P.length := by simp [b]
  have bound : i∈db ↔ i<block.table.size := List.mem_range
  have alive : i∈FrozenAnchorRectangleQuery.live block ↔ (FrozenAnchorCoordinates.read block.positions i).1.2=true := Iff.rfl
  have H (kind : QKind) (iskind : kind=.oneH ∨ kind=.allH) :
      i∈search kind k P cut texts block ↔ i<block.table.size ∧ (FrozenAnchorCoordinates.read block.positions i).1.2=true ∧
        meets kind k P cut (key texts block i).2 := by
    have spec := (indexed_two_sided_hamming_nesting db unique (FrozenAnchorRectangleQuery.live block) left right P.length k a b la lb).1 i
    have equivalence : meets kind k P cut (key texts block i).2 ↔
        a.length≤(left i).length ∧ b.length≤(right i).length ∧ hd a ((left i).take a.length)+hd b ((right i).take b.length)≤k := by
      constructor
      · rintro ⟨l,lf,r,rf,matched⟩
        have good : ((left i).take l).length=a.length ∧ ((right i).take r).length=b.length ∧ hd a ((left i).take l)+hd b ((right i).take r)≤k := by rcases iskind with rfl|rfl <;> exact matched
        rw [List.length_take_of_le lf,List.length_take_of_le rf] at good
        obtain ⟨rfl,rfl,good⟩:=good;exact ⟨lf,rf,good⟩
      · rintro ⟨l,r,good⟩
        refine ⟨a.length,l,b.length,r,?_⟩
        rcases iskind with rfl|rfl <;> exact ⟨List.length_take_of_le l,List.length_take_of_le r,good⟩
    rw [equivalence,←bound,←alive]
    rcases iskind with rfl|rfl <;> exact spec
  cases κ with
  | oneH=>exact H _ (Or.inl rfl)
  | allH=>exact H _ (Or.inr rfl)
  | oneE|allE=>
    rw [←bound,←alive]
    exact (indexed_two_sided_edit_nesting db unique (FrozenAnchorRectangleQuery.live block) left right P.length k a b la lb).1 i

private theorem block_center (κ : QKind) (k : ℕ) (P : List ℕ) (cut : ℕ) (texts : ℕ→List ℕ) (b : Block) (ready : Ready b) (x : ℕ) :
    (∃ i∈search κ k P cut texts b,(FrozenAnchorCoordinates.read b.positions i).1.1=x) ↔
      ∃ entry,(x,entry)∈view texts b ∧ meets κ k P cut entry.2 := by
  constructor
  · rintro ⟨i,good,center⟩
    obtain ⟨bound,alive,ok⟩:=(frozen_search ..).mp good
    exact ⟨key texts b i,(block_lookup texts b ready ..).mpr ⟨i,bound,Prod.ext center alive,rfl⟩,ok⟩
  · rintro ⟨a,actual,hit⟩
    obtain ⟨i,bound,xpos,word⟩:=(block_lookup texts b ready ..).mp actual
    exact ⟨i,(frozen_search ..).mpr ⟨bound,congrArg Prod.snd xpos,word ▸ hit⟩,congrArg Prod.fst xpos⟩

private theorem current_hits (κ : QKind) (k : ℕ) (P : List ℕ) (p t : W) (alpha reach slot : ℕ)
    (tree : RowSeq) (ok : Sound IndexedAnchorRows.operations tree) (source : flatten tree=(parseRuns t).map packed)
    (texts : ℕ→List ℕ) (bs : List Block) (well : ∀ b∈bs, Ready b)
    (state : (pool texts bs).Perm (snapshot tree (fragmentSpelling t) alpha reach)) (x : ℕ) :
    (∃ b∈bs,∃ i∈search κ k P (splitAtSlot p alpha slot) texts b,(FrozenAnchorCoordinates.read b.positions i).1.1=x) ↔
    ∃ i∈queryAt κ k P p t alpha reach slot,rawBoundary t (i+1)=x := by
  let cut:=splitAtSlot p alpha slot
  constructor
  · rintro ⟨b,inside,i,hit,center⟩
    obtain ⟨⟨d,w⟩,atBlock,matched⟩:=(block_center κ k P cut texts b (well b inside) x).mp ⟨i,hit,center⟩
    have inPool : (x,d,w)∈pool texts bs := List.mem_flatMap.mpr ⟨b,inside,atBlock⟩
    have found:=state.mem_iff.mp inPool
    obtain ⟨q,good,actual,word⟩:=(exact_catalog t tree alpha reach ok source x w).mp ⟨d,found⟩
    refine ⟨q,(rectangle_semantics ..).mpr ⟨good,?_⟩,actual⟩
    change meets κ k P cut (runAnchorWords t q reach)
    rw [word];exact matched
  · rintro ⟨q,hit,center⟩
    obtain ⟨good,matched⟩:=(rectangle_semantics ..).mp hit
    obtain ⟨d,present⟩:=(exact_catalog t tree alpha reach ok source x (runAnchorWords t q reach)).mpr ⟨q,good,center,rfl⟩
    have member:=state.mem_iff.mpr present
    obtain ⟨b,inside,inBlock⟩:=List.mem_flatMap.mp member
    obtain ⟨i,matchAt,actual⟩:=(block_center κ k P cut texts b (well b inside) x).mpr ⟨(d,runAnchorWords t q reach),inBlock,matched⟩
    exact ⟨b,inside,i,matchAt,actual⟩

private theorem abstract_records (κ : QKind) (k v : ℕ) (P : List ℕ) (p t : W) (alpha reach : ℕ) (r : SplitRecord) :
    r∈records κ k v P p t alpha reach ↔ ∃ slot<(slots p alpha).length,∃ i∈queryAt κ k P p t alpha reach slot,
      r=(slot,v,rawBoundary t (i+1)) := by
  classical
  simp only [records,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨s,hs,i,⟨_,hi⟩,eq⟩;exact ⟨s,hs,i,hi,eq.symm⟩
  · rintro ⟨s,hs,i,hi,eq⟩;exact ⟨s,hs,i,⟨((rectangle_semantics ..).mp hi).1,hi⟩,eq.symm⟩

theorem solution (κ : QKind) (k v : ℕ) (P : List ℕ) (p t : List ParseSymbol) (alpha reach : ℕ)
    (tree : RowSeq) (ok : Sound IndexedAnchorRows.operations tree) (source : flatten tree=(parseRuns t).map packed)
    (texts : ℕ→List ℕ) (bs : List Block) (well : ∀ b∈bs,Ready b)
    (state : (pool texts bs).Perm (snapshot tree (fragmentSpelling t) alpha reach)) :
    results κ k v P p alpha texts bs=(records κ k v P p t alpha reach : Set SplitRecord) ∧
    ∀ b∈bs,∀ slot (id : ℕ),id∈search κ k P (splitAtSlot p alpha slot) texts b →
      (FrozenAnchorCoordinates.read b.positions id).1.2=true ∧
      (FrozenAnchorCoordinates.read b.positions id).2≤Nat.clog 2 (b.table.size+1)+1 := by
  constructor
  · ext r
    change (∃ slot<(slots p alpha).length,∃ b∈bs,∃ id∈search κ k P (splitAtSlot p alpha slot) texts b,
      r=(slot,v,(FrozenAnchorCoordinates.read b.positions id).1.1)) ↔ r∈records κ k v P p t alpha reach
    rw [abstract_records]
    constructor
    · rintro ⟨s,hs,b,hb,i,hi,rfl⟩
      obtain ⟨j,hj,pos⟩:=(current_hits κ k P p t alpha reach s tree ok source texts bs well state _).mp ⟨b,hb,i,hi,rfl⟩
      exact ⟨s,hs,j,hj,by rw [pos]⟩
    · rintro ⟨s,hs,j,hj,rfl⟩
      obtain ⟨b,hb,i,hi,pos⟩:=(current_hits κ k P p t alpha reach s tree ok source texts bs well state _).mpr ⟨j,hj,rfl⟩
      exact ⟨s,hs,b,hb,i,hi,by rw [pos]⟩
  · intro b hb slot i hi
    obtain ⟨bound,alive,_⟩:=(frozen_search ..).mp hi
    obtain ⟨cap,lookup⟩:=stable_rows b (well b hb)
    exact ⟨alive,(lookup i bound).2.le.trans (Nat.succ_le_succ cap)⟩
