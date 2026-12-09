-- Prove2me | solution 1 for DynApproxIdx.Main.clipped_fragment_edge_anchors
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:59.328541+00:00
-- url     : https://prove2.me/submissions/c4d74f6b-c507-411a-8fa6-3d3817c803dd

import Definitions.hex_e8.hex_90.Def_DynApproxIdx_Main_ClippedAnchorEdges
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

open DynApproxIdx.Main DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.ClippedAnchor PMEdits.Main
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

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_subadd (p s : W) : (runLevel (p++s)).length ≤ (runLevel p).length+(runLevel s).length := by
  simp only [runLevel,List.length_map]
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append,rows_length]
      split <;> simp [parseRuns]
    | cons y ys =>
      rw [List.cons_append,rows_length,rows_length x (y::ys)]
      change _ + (if (y::(ys++s)).head?=some x then 0 else 1) ≤ _
      simp only [List.head?_cons]
      by_cases h : some y = some x <;> simp [h] at * <;> omega

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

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


private def mass (op : FragmentPass) (s : W) :=
  match op with
  | .runs => (runLevel s).length
  | .half _ => s.length

private theorem mass_bounds (op : FragmentPass) (s : W) :
    (op.apply s).length ≤ mass op s ∧ mass op s ≤ s.length := by
  cases op with
  | runs => exact ⟨le_rfl,run_len s⟩
  | half side => exact ⟨half_len side s,le_rfl⟩
private theorem mass_add (op : FragmentPass) (p s : W) :
    mass op (p++s) ≤ mass op p+mass op s := by
  cases op with
  | runs => exact run_subadd p s
  | half _ => simp [mass]
private theorem cap_row (r : Option FragmentRow) : mass .runs (rowTokens r) ≤ 1 := by
  cases r with
  | none => simp [rowTokens,mass,runLevel,parseRuns]
  | some v =>
    obtain ⟨x,n⟩ := v
    cases n with
    | zero => simp [rowTokens,mass,runLevel,parseRuns]
    | succ n => simp [rowTokens,mass,runLevel,rep_rows]
private theorem cap_side (op : FragmentPass) (rev : Bool) (s : W) :
    mass op (rowTokens (clipFragmentEnd op rev s).1) ≤ 1 := by
  cases op with
  | runs => exact cap_row _
  | half side =>
    cases s with
    | nil => simp [clipFragmentEnd,mass,rowTokens]
    | cons x xs =>
      cases rev <;> by_cases mem : x∈side <;> simp [clipFragmentEnd,mass,rowTokens,mem]
private theorem cut_cap (op : FragmentPass) (s : W) :
    mass op (rowTokens (fragmentCut op s).left) ≤ 1 ∧ mass op (rowTokens (fragmentCut op s).right) ≤ 1 :=
  ⟨cap_side op false s,cap_side op true _⟩

private abbrev vol (s : W) := (fragmentSpelling s).length
private theorem vol_app (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
private def Core (h offset : ℕ) (large little : W) :=
  little.length ≤ 2*h ∨ ∃ l r a b mid : W,
    large=l++mid++r ∧ little=a++mid++b ∧ a.length ≤ h ∧ b.length ≤ h ∧ vol l=offset+vol a

private theorem next_core (h off : ℕ) (u v : W) (op : FragmentPass) (old : Core h off u v) :
    Core (h+1) off (op.apply u) (op.apply v) := by
  rcases old with small|⟨l,r,a,b,m,large,little,al,bl,align⟩
  · left
    have le := (mass_bounds op v).1.trans (mass_bounds op v).2
    omega
  · let z:=fragmentCut op m
    let L:=rowTokens z.left
    let R:=rowTokens z.right
    have ⟨lc,rc⟩ := cut_cap op m
    change mass op L ≤ 1 at lc
    change mass op R ≤ 1 at rc
    obtain ⟨split,_,_,protect⟩ := cut_spec op m
    change m=L++z.middle++R at split
    by_cases empty : z.middle=[]
    · left
      rw [little,split,empty,List.append_nil]
      have a0 := (mass_bounds op a).2
      have b0 := (mass_bounds op b).2
      have ll := mass_add op L R
      have mid := mass_add op a (L++R)
      have all := mass_add op (a++(L++R)) b
      have out := (mass_bounds op (a++(L++R)++b)).1
      omega
    · right
      refine ⟨op.apply (l++L),op.apply (R++r),op.apply (a++L),op.apply (R++b),op.apply z.middle,
        by rw [large];exact protect l r empty,by rw [little];exact protect a b empty,?_,?_,?_⟩
      · have grow := mass_add op a L
        have can := (mass_bounds op (a++L)).1
        have prev := (mass_bounds op a).2
        omega
      · have grow := mass_add op R b
        have can := (mass_bounds op (R++b)).1
        have prev := (mass_bounds op b).2
        omega
      · simp only [vol,pass_spelling,fragmentSpelling,List.flatMap_append,List.length_append] at align ⊢
        omega

private theorem path_core (h off : ℕ) (U V : ℕ→W) (lv z : ℕ) (ops : List FragmentPass)
    (pu : CompressionPath U lv ops) (pv : CompressionPath V lv ops) (ok : z ≤ ops.length)
    (initial : Core h off (U lv) (V lv)) : Core (h+z) off (U (lv+z)) (V (lv+z)) := by
  induction ops generalizing h lv z with
  | nil =>
    have zero : z=0 := by simpa using ok
    simpa [zero] using initial
  | cons op ops ih =>
    cases z with
    | zero => simpa using initial
    | succ z =>
      have first := next_core h off (U lv) (V lv) op initial
      rw [←pu.1,←pv.1] at first
      have rest := ih (h+1) (lv+1) z pu.2 pv.2 (by simpa using ok) first
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

private def decode : ParseSymbol → Row
  | .power x n => (x,n)
  | x => (x,1)
private theorem decode_runs (s : W) : (runLevel s).map decode=parseRuns s := by
  simp [runLevel,List.map_map,Function.comp_def,decode]
private theorem decode_spells (s : W) : vol (expand (s.map decode))=vol s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [vol,expand,fragmentSpelling,decode,ParseSymbol.spell,List.flatMap_replicate,List.length_flatten] at ih ⊢ <;> omega

private def RowCore (h off : ℕ) (large little : Rows) :=
  little.length ≤ 2*h ∨ ∃ (l r a b mid : Rows),
    large=l++mid++r ∧ little=a++mid++b ∧ a.length ≤ h ∧ b.length ≤ h ∧ vol (expand l)=off+vol (expand a)

private theorem row_core (h off : ℕ) (U V : W) (core : Core h off U V) :
    RowCore (h+1) off (parseRuns U) (parseRuns V) := by
  have next := next_core h off U V .runs core
  rcases next with small|⟨l,r,a,b,m,up,vp,al,bl,loc⟩
  · left;simpa [FragmentPass.apply,runLevel] using small
  · right
    refine ⟨l.map decode,r.map decode,a.map decode,b.map decode,m.map decode,?_,?_,by simpa using al,by simpa using bl,?_⟩
    · simpa only [FragmentPass.apply,decode_runs,List.map_append] using congrArg (List.map decode) up
    · simpa only [FragmentPass.apply,decode_runs,List.map_append] using congrArg (List.map decode) vp
    · simpa only [decode_spells] using loc

private theorem edge_count_bound (s : W) (h a r : ℕ) :
    (centers s h a r).length ≤ (2*(h+r+1))*(2*(a+1)) := by
  let f:=fun q => let rows:=parseRuns s
                   let row:=rows.getD q (ParseSymbol.letter 0,0)
                   let off:=(expand (rows.take q)).length
                   (offsets row.2 a).map (fun j => endpoint s (off+j))
  have small (q : ℕ) : (f q).length ≤ 2*(a+1) := by
    simpa [f] using offset_length ((parseRuns s).getD q (ParseSymbol.letter 0,0)).2 a
  have large (l : List ℕ) : (l.flatMap f).length ≤ l.length*(2*(a+1)) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have xsm := small x
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul];omega
  exact (large _).trans (Nat.mul_le_mul_right _ (offset_length ..))

private theorem raw_center (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    endpoint s ((expand pre).length+j)=vol (expand pre)+(j+1)*x.spell.length := by
  have de := (table_rows s).1.symm
  rw [row] at de
  have eq : s=expand pre++(List.replicate n x++expand post) := by simpa [expand] using de
  rw [endpoint,eq,Nat.add_assoc,List.take_length_add_append,
      List.take_append_of_le_length (by simp;omega : j+1 ≤ (List.replicate n x).length)]
  simp [vol,fragmentSpelling,List.take_replicate,min_eq_left (show j+1 ≤ n by omega),List.flatMap_replicate,List.length_flatten]

private theorem at_edge (s : W) (pre post : Rows) (x : ParseSymbol) (n j h a r : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h1 : j∈offsets n a)
    (edge : pre.length ≤ h+r ∨ (parseRuns s).length ≤ pre.length+(h+r)+1) :
    endpoint s ((expand pre).length+j)∈centers s h a r := by
  have real : pre.length < (parseRuns s).length := by simp [row]
  have z : ((parseRuns s).getD pre.length (ParseSymbol.letter 0,0))=(x,n) := by
    simp [row,List.getD_eq_getElem?_getD]
  apply List.mem_flatMap.mpr
  refine ⟨pre.length,(offset_mem ..).mpr ⟨real,edge⟩,?_⟩
  rw [z,row,List.take_left]
  exact List.mem_map.mpr ⟨j,h1,rfl⟩

private theorem pin_row {pre pre' post post' : Rows} {x y : Row} (same : pre++x::post=pre'++y::post')
    (len : pre.length=pre'.length) : pre=pre' ∧ x=y ∧ post=post' := by
  have left := congrArg (List.take pre.length) same
  rw [List.take_left,len,List.take_left] at left
  subst pre'
  have eq := List.append_cancel_left same
  exact ⟨rfl,(List.cons.inj eq).1,(List.cons.inj eq).2⟩

private theorem edge_or_old (g s : W) (off h a r i : ℕ) (core : RowCore (h+1) off (parseRuns g) (parseRuns s))
    (ok : i<s.length) (enabled : RunBoundaryAnchor s i a) :
    endpoint s i ∈ centers s h a r ∨
    ∃ j, j<g.length ∧ RunBoundaryAnchor g j a ∧ endpoint g j=off+endpoint s i ∧
      runAnchorWords g j r=runAnchorWords s i r := by
  obtain ⟨pre,post,x,n,d,row,fit,idx,_⟩ := covers_tokens s i ok
  have live : pre.length < (parseRuns s).length := by simp [row]
  have offsetOk := (anchored_offset s pre post x n d a row fit).mp (idx ▸ enabled)
  by_cases near : pre.length ≤ h+r ∨ (parseRuns s).length ≤ pre.length+(h+r)+1
  · left;rw [idx];exact at_edge s pre post x n d h a r row offsetOk near
  · right
    rcases core with tiny|⟨L,R,A,B,M,gRow,sRow,smA,smB,aligned⟩
    · omega
    · have l := congrArg List.length sRow
      simp only [List.length_append] at l
      let q:=pre.length-A.length
      have inside : q < M.length := by dsimp [q];omega
      let front:=M.take q
      let tail:=M.drop (q+1)
      let y:=M[q]
      have fL : front.length=q := List.length_take_of_le inside.le
      have tL : tail.length=M.length-(q+1) := List.length_drop
      have fcap : r≤front.length := by dsimp [q] at fL;omega
      have tcap : r≤tail.length := by dsimp [q] at tL;omega
      have ms : M=front++y::tail := by
        have eq := List.take_append_drop q M
        rw [List.drop_eq_getElem_cons inside] at eq
        exact eq.symm
      have loc : parseRuns s=(A++front)++y::(tail++B) := by rw [sRow,ms];simp [List.append_assoc]
      have old : parseRuns g=(L++front)++y::(tail++R) := by rw [gRow,ms];simp [List.append_assoc]
      have prelen : pre.length=(A++front).length := by rw [List.length_append,fL];dsimp [q];omega
      obtain ⟨preEq,tag,postEq⟩ := pin_row (row.symm.trans loc) prelen
      rw [←tag] at old loc
      let j:=(expand (L++front)).length+d
      refine ⟨j,(row_at g _ _ x n d old fit).1,(anchored_offset g _ _ x n d a old fit).mpr offsetOk,?_,?_⟩
      · rw [idx,raw_center s pre post x n d row fit,preEq]
        change endpoint g ((expand (L++front)).length+d)=_
        rw [raw_center g _ _ x n d old fit]
        simp only [expand,List.flatMap_append,vol_app] at aligned ⊢
        omega
      · rw [idx,row_words s pre post x n d r row fit,preEq,postEq]
        change runAnchorWords g ((expand (L++front)).length+d) r=_
        rw [row_words g _ _ x n d r old fit]
        have takeShared (z : Rows) : takeLast (z++front) r=takeLast front r := by
          simp only [takeLast,List.reverse_append,List.take_append_of_le_length (by simpa using fcap : r ≤ front.reverse.length)]
        simp only [takeShared,List.take_append_of_le_length tcap]

theorem solution (h alpha reach : ℕ) (ops : List FragmentPass)
    (A X B : List ℕ) (global localLayer : ℕ→List ParseSymbol)
    (pg : CompressionPath global 0 ops) (pc : CompressionPath localLayer 0 ops)
    (g0 : global 0=(A++X++B).map ParseSymbol.letter) (c0 : localLayer 0=X.map ParseSymbol.letter)
    (fit : h ≤ ops.length) :
    let localTokens:=localLayer h
    let globalTokens:=global h
    let edges:=centers localTokens h alpha reach
    edges.length ≤ (2*(h+reach+1))*(2*(alpha+1)) ∧
    ∀ i < localTokens.length, RunBoundaryAnchor localTokens i alpha →
      endpoint localTokens i ∈ edges ∨
      ∃ j < globalTokens.length, RunBoundaryAnchor globalTokens j alpha ∧
        endpoint globalTokens j=A.length+endpoint localTokens i ∧
        runAnchorWords globalTokens j reach=runAnchorWords localTokens i reach := by
  have base : Core 0 A.length (global 0) (localLayer 0) := by
    right
    refine ⟨A.map ParseSymbol.letter,B.map ParseSymbol.letter,[],[],X.map ParseSymbol.letter,
      by simp [g0],by simp [c0],by simp,by simp,?_⟩
    simp [vol,fragmentSpelling,List.flatMap_map,ParseSymbol.spell]
  have core := path_core 0 A.length global localLayer 0 h ops pg pc fit base
  simp only [Nat.zero_add] at core
  exact ⟨edge_count_bound ..,fun i ok anchor => edge_or_old _ _ _ _ _ _ i (row_core h A.length _ _ core) ok anchor⟩
