-- Prove2me | solution 1 for DynApproxIdx.Main.dynamic_paired_errata_report
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-17T23:32:46.625662+00:00
-- url     : https://prove2.me/submissions/f4750f6e-cce6-4f1e-aeba-0e4a7ee04e17

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

namespace DynApproxIdx.Main.PairedStaticRectangles

private theorem mem_crossFor {id x y i : ℕ} {xs ys : List ℕ} :
    (x,y,i) ∈ crossFor id xs ys ↔ i=id ∧ x∈xs ∧ y∈ys := by
  simp only [crossFor, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    injection h with h1 h2
    injection h2 with h3 h4
    subst a; subst b; subst i
    exact ⟨rfl,ha,hb⟩
  · rintro ⟨rfl,hx,hy⟩
    exact ⟨x,hx,y,hy,rfl⟩

private theorem mem_points {ids : List ℕ} {left right : Ranks} {x y id : ℕ} :
    (x,y,id) ∈ points ids left right ↔ id∈ids ∧ x∈left id ∧ y∈right id := by
  simp only [points,List.mem_flatMap,mem_crossFor]
  constructor
  · rintro ⟨j,hj,rfl,hx,hy⟩; exact ⟨hj,hx,hy⟩
  · rintro ⟨hi,hx,hy⟩; exact ⟨id,hi,rfl,hx,hy⟩

private theorem rectangle_iff {ids : List ℕ} {left right : Ranks} {live : Set ℕ}
    {a b : Interval} {id : ℕ} :
    rectLabel (points ids left right) live a b id ↔
      id∈ids ∧ id∈live ∧ (∃ x∈left id, In a x) ∧ (∃ y∈right id, In b y) := by
  constructor
  · rintro ⟨i,hi,p,hp,hid⟩
    obtain ⟨hl,q,hq,hx₁,hx₂,hy₁,hy₂⟩ := hi
    obtain ⟨z,hz,hzlive⟩ := hl
    have hqp : q=p := Option.some.inj (hq.symm.trans hp)
    have hzp : z=p := Option.some.inj (hz.symm.trans hp)
    subst q; subst z
    rcases p with ⟨x,y,j⟩
    dsimp at hid
    subst j
    have hm : (x,y,id) ∈ points ids left right := List.mem_iff_getElem?.2 ⟨i,hp⟩
    obtain ⟨hids,hx,hy⟩ := mem_points.mp hm
    exact ⟨hids,hzlive,⟨x,hx,hx₁,hx₂⟩,⟨y,hy,hy₁,hy₂⟩⟩
  · rintro ⟨hids,hlive,⟨x,hx,hxa⟩,⟨y,hy,hyb⟩⟩
    have hm : (x,y,id) ∈ points ids left right := mem_points.mpr ⟨hids,hx,hy⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨i,⟨⟨(x,y,id),hi,hlive⟩,(x,y,id),hi,hxa.1,hxa.2,hyb.1,hyb.2⟩,(x,y,id),hi,rfl⟩

private theorem sideHit_iff {qs : List Interval} {xs : List ℕ} :
    sideHit qs xs ↔ ∃ a∈qs, ∃ x∈xs, In a x := by
  unfold sideHit selected select
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,hxa⟩ := List.mem_flatMap.1 hx
    exact ⟨a,ha,x,(List.mem_filter.1 hxa).1,of_decide_eq_true (List.mem_filter.1 hxa).2⟩
  · rintro ⟨a,ha,x,hx,hax⟩
    exact ⟨x,List.mem_flatMap.2 ⟨a,ha,List.mem_filter.2 ⟨hx,decide_eq_true hax⟩⟩⟩

private theorem all_rectangles_iff {ids : List ℕ} {left right : Ranks} {live : Set ℕ}
    {qa qb : List Interval} {id : ℕ} :
    pairHit (points ids left right) live qa qb id ↔
      id∈ids ∧ id∈live ∧ sideHit qa (left id) ∧ sideHit qb (right id) := by
  rw [sideHit_iff,sideHit_iff]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    obtain ⟨hi,hl,hx,hy⟩ := rectangle_iff.mp h
    exact ⟨hi,hl,⟨a,ha,hx⟩,⟨b,hb,hy⟩⟩
  · rintro ⟨hi,hl,⟨a,ha,hxa⟩,⟨b,hb,hyb⟩⟩
    exact ⟨a,ha,b,hb,rectangle_iff.mpr ⟨hi,hl,hxa,hyb⟩⟩

private theorem length_crossFor (id : ℕ) (xs ys : List ℕ) :
    (crossFor id xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [crossFor]
  | cons x xs ih => simp [crossFor,List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]

private theorem rectValues_mem {pts : List Point} {live : Finset ℕ} {a b : Interval} {id : ℕ} :
    id∈rectValues pts live a b ↔ rectLabel pts (live : Set ℕ) a b id := by
  simp only [rectValues,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,⟨hm,hl,ha,hb⟩,hid⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨i,⟨⟨p,hi,hl⟩,p,hi,ha.1,ha.2,hb.1,hb.2⟩,p,hi,hid⟩
  · rintro ⟨i,⟨⟨p,hp,hl⟩,q,hq,hxa,hxb,hya,hyb⟩,r,hr,hid⟩
    have hqp := Option.some.inj (hq.symm.trans hp)
    have hrp := Option.some.inj (hr.symm.trans hp)
    subst q; subst r
    exact ⟨p,⟨List.mem_iff_getElem?.2 ⟨i,hp⟩,hl,⟨hxa,hxb⟩,⟨hya,hyb⟩⟩,hid⟩

private theorem allValues_mem {ids : List ℕ} {left right : Ranks} {live : Finset ℕ}
    {qa qb : List Interval} {id : ℕ} :
    id ∈ allValues (points ids left right) live qa qb ↔
      id∈ids ∧ id∈live ∧ sideHit qa (left id) ∧ sideHit qb (right id) := by
  have h : id ∈ allValues (points ids left right) live qa qb ↔
      pairHit (points ids left right) (live : Set ℕ) qa qb id := by
    simp only [allValues,pairHit,List.mem_flatMap,rectValues_mem]
  exact h.trans (by simpa using (all_rectangles_iff (ids:=ids) (left:=left) (right:=right)
    (live:=(live : Set ℕ)) (qa:=qa) (qb:=qb) (id:=id)))

private theorem count_rect_row (label target x : ℕ) (ys : List ℕ) (live : Finset ℕ)
    (a b : Interval) :
    (rectValues (ys.map fun y => (x,y,label)) live a b).count target =
      if label=target ∧ label∈live ∧ In a x then (select b ys).length else 0 := by
  induction ys with
  | nil => simp [rectValues,select]
  | cons y ys ih =>
    by_cases he : label=target
    · subst target
      by_cases hl : label∈live <;> by_cases ha : In a x <;> by_cases hb : In b y <;>
        simp [rectValues,select,hl,ha,hb] at ih ⊢ <;> omega
    · have he' : target ≠ label := Ne.symm he
      by_cases hl : label∈live <;> by_cases ha : In a x <;> by_cases hb : In b y <;>
        simp [rectValues,select,he,he',hl,ha,hb] at ih ⊢ <;> omega

private theorem count_rectFor (label target : ℕ) (xs ys : List ℕ) (live : Finset ℕ)
    (a b : Interval) :
    (rectValues (crossFor label xs ys) live a b).count target =
      if label=target ∧ label∈live then (select a xs).length*(select b ys).length else 0 := by
  induction xs with
  | nil => simp [crossFor,rectValues,select]
  | cons x xs ih =>
    have h : rectValues (crossFor label (x::xs) ys) live a b =
        rectValues (ys.map fun y => (x,y,label)) live a b ++
        rectValues (crossFor label xs ys) live a b := by
      simp [crossFor,rectValues,List.flatMap_cons,List.filter_append,List.map_append]
    rw [h,List.count_append,count_rect_row,ih]
    by_cases he : label=target
    · subst target
      by_cases hl : label∈live <;> by_cases hx : In a x <;>
        simp [hl,hx,select,Nat.add_mul,Nat.add_comm]
    · simp [he]

private theorem count_rectangle {ids : List ℕ} (hn : ids.Nodup) (left right : Ranks)
    (live : Finset ℕ) (a b : Interval) (id : ℕ) :
    (rectValues (points ids left right) live a b).count id =
      if id∈ids ∧ id∈live then (select a (left id)).length*(select b (right id)).length else 0 := by
  induction ids with
  | nil => simp [points,rectValues]
  | cons j ids ih =>
    have hn' := List.nodup_cons.mp hn
    have h : rectValues (points (j::ids) left right) live a b =
      rectValues (crossFor j (left j) (right j)) live a b ++ rectValues (points ids left right) live a b := by
      simp [points,rectValues,List.flatMap_cons,List.filter_append,List.map_append]
    rw [h,List.count_append,count_rectFor,ih hn'.2]
    by_cases hj : j=id
    · subst j
      simp [hn'.1]
    · simp [hj,Ne.symm hj,List.mem_cons]

private theorem count_rectangles_right (pts : List Point) (live : Finset ℕ)
    (a : Interval) (qb : List Interval) (id : ℕ) :
    (qb.flatMap (fun b => rectValues pts live a b)).count id =
      (qb.map (fun b => (rectValues pts live a b).count id)).sum := List.count_flatMap

private theorem count_all_rectangles {ids : List ℕ} (hn : ids.Nodup) (left right : Ranks)
    (live : Finset ℕ) (qa qb : List Interval) (id : ℕ) :
    (allValues (points ids left right) live qa qb).count id =
      if id∈ids ∧ id∈live then
        (selected qa (left id)).length*(selected qb (right id)).length else 0 := by
  have hsingle (a : Interval) : (qb.flatMap (fun b => rectValues (points ids left right) live a b)).count id =
      if id∈ids ∧ id∈live then (select a (left id)).length*(selected qb (right id)).length else 0 := by
    induction qb with
    | nil => simp [selected]
    | cons b qb ih =>
      rw [List.flatMap_cons,List.count_append,count_rectangle hn,ih]
      by_cases h : id∈ids ∧ id∈live <;> simp [h,selected,List.flatMap_cons,Nat.mul_add]
  induction qa with
  | nil => simp [allValues,selected]
  | cons a qa ih =>
    have h : allValues (points ids left right) live (a::qa) qb =
      (qb.flatMap (fun b => rectValues (points ids left right) live a b)) ++
        allValues (points ids left right) live qa qb := by simp [allValues,List.flatMap_cons]
    rw [h,List.count_append,hsingle,ih]
    by_cases h : id∈ids ∧ id∈live <;> simp [h,selected,List.flatMap_cons,Nat.add_mul]

private theorem fixed_split_report {ids : List ℕ} (hn : ids.Nodup) (left right : Ranks)
    (live : Finset ℕ) (qa qb : List Interval) (matchesL matchesR : ℕ → Prop) (dL dR : ℕ)
    (hL : ∀ id∈ids, sideHit qa (left id) ↔ matchesL id)
    (hR : ∀ id∈ids, sideHit qb (right id) ↔ matchesR id)
    (hmL : ∀ id∈ids, (selected qa (left id)).length ≤ dL)
    (hmR : ∀ id∈ids, (selected qb (right id)).length ≤ dR) :
    (∀ id, id ∈ allValues (points ids left right) live qa qb ↔
       id∈ids ∧ id∈live ∧ matchesL id ∧ matchesR id) ∧
    (∀ id, (allValues (points ids left right) live qa qb).count id ≤ dL*dR) := by
  constructor
  · intro id
    rw [allValues_mem]
    constructor
    · rintro ⟨hi,hl,ha,hb⟩
      exact ⟨hi,hl,(hL id hi).mp ha,(hR id hi).mp hb⟩
    · rintro ⟨hi,hl,ha,hb⟩
      exact ⟨hi,hl,(hL id hi).mpr ha,(hR id hi).mpr hb⟩
  · intro id
    rw [count_all_rectangles hn]
    split
    · rename_i h; exact Nat.mul_le_mul (hmL id h.1) (hmR id h.1)
    · exact Nat.zero_le _

private theorem picked_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    pickedIndices (x::xs) p =
      (if p x then [0] else []) ++ (pickedIndices xs p).map Nat.succ := by
  unfold pickedIndices
  rw [List.length_cons, List.range_succ_eq_map]
  cases h : p x <;> simp [List.filter_map, Function.comp_def,h]

private theorem picked_length {α : Type} (xs : List α) (p : α → Bool) :
    (pickedIndices xs p).length = (xs.filter p).length := by
  induction xs with
  | nil => simp [pickedIndices]
  | cons x xs ih =>
    rw [picked_cons]
    cases h : p x <;> simp [h,ih,Nat.add_comm]

private theorem picked_read {α : Type} (xs : List α) (p : α → Bool) :
    (pickedIndices xs p).filterMap (fun i => xs[i]?) = xs.filter p := by
  induction xs with
  | nil => simp [pickedIndices]
  | cons x xs ih =>
    rw [picked_cons]
    cases h : p x <;> simp [h,List.filterMap_append,List.filterMap_map,Function.comp_def,ih]

private theorem picked_mem {α : Type} {xs : List α} {p : α → Bool} {i : ℕ} :
    i∈pickedIndices xs p ↔ ∃ x, xs[i]? = some x ∧ p x = true := by
  simp only [pickedIndices,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h₁,h₂⟩
    cases h : xs[i]? with
    | none => simp [h] at h₂
    | some x => exact ⟨x,rfl,by simpa [h] using h₂⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨(List.getElem?_eq_some_iff.mp hx).1,by simp [hx,hp]⟩

private theorem oracle_labels_perm (pts : List Point) (live : Finset ℕ) (a b : Interval)
    (out : List ℕ) (hn : out.Nodup)
    (h : ∀ i, i∈out ↔ i∈inRect pts (livePoints pts (live : Set ℕ)) a.1 a.2 b.1 b.2) :
    ((out.filterMap fun i => pts[i]?).map fun p => p.2.2).Perm (rectValues pts live a b) := by
  let p : Point → Bool := fun q => decide (q.2.2∈live ∧ In a q.1 ∧ In b q.2.1)
  have hm (i : ℕ) : i∈pickedIndices pts p ↔ i∈out := by
    rw [picked_mem,h]
    constructor
    · rintro ⟨q,hq,hp⟩
      obtain ⟨hl,ha,hb⟩ := of_decide_eq_true hp
      exact ⟨⟨q,hq,hl⟩,q,hq,ha.1,ha.2,hb.1,hb.2⟩
    · rintro ⟨⟨q,hq,hl⟩,r,hr,hx₁,hx₂,hy₁,hy₂⟩
      have he := Option.some.inj (hr.symm.trans hq)
      subst r
      exact ⟨q,hq,decide_eq_true ⟨hl,⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩⟩
  have nd : (pickedIndices pts p).Nodup := List.nodup_range.filter _
  have hp : out.Perm (pickedIndices pts p) :=
    (List.perm_ext_iff_of_nodup hn nd).2 fun i => (hm i).symm
  have hh := (hp.filterMap (fun i => pts[i]?)).map (fun q => q.2.2)
  rw [picked_read] at hh
  exact hh

end DynApproxIdx.Main.PairedStaticRectangles

namespace DynApproxIdx.Main.DelayedDyadicCover

private theorem size_pos (l : ℕ) : 0 < size l := Nat.pow_pos (by decide)

private theorem size_succ (l : ℕ) : size (l+1) = size l * 2 := by simp [size, Nat.pow_succ]

private theorem div_succ (n l : ℕ) : n / size (l+1) = (n / size l) / 2 := by
  rw [size_succ, Nat.div_div_eq_div_mul]

private theorem rank_bounds (n l : ℕ) :
    startRank n l ≤ frontierRank n l ∧
    frontierRank n l - startRank n l ≤ (if l = 0 then 5 else 3) := by
  unfold startRank
  rw [frontierRank]
  cases l with
  | zero =>
    change 2 * (n / 2 - 2) ≤ n ∧ n - 2 * (n / 2 - 2) ≤ 5
    omega
  | succ l =>
    rw [frontierRank, div_succ]
    simp only [Nat.succ_ne_zero, if_false]
    omega

private theorem frontier_next (n l : ℕ) : frontier n (l+1) = startRank n l * size l := by
  unfold frontier startRank
  rw [size_succ]
  ac_rfl

private theorem frontier_zero (n : ℕ) : frontier n 0 = n := by simp [frontier, frontierRank, size]

private theorem frontier_step_le (n l : ℕ) : frontier n (l+1) ≤ frontier n l := by
  rw [frontier_next]
  exact Nat.mul_le_mul_right _ (rank_bounds n l).1

private theorem frontier_range_le (n l f : ℕ) : frontier n (l+f) ≤ frontier n l := by
  induction f with
  | zero => rfl
  | succ f ih => exact (frontier_step_le n (l+f)).trans ih

private theorem frontier_final (n : ℕ) : frontier n (Nat.clog 2 (n+1)) = 0 := by
  generalize e : Nat.clog 2 (n+1) = l
  have hlt : n < size l := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    rw [e] at h
    exact h
  cases l with
  | zero =>
    rw [frontier_zero]
    simpa [size] using hlt
  | succ l => simp [frontier, frontierRank, Nat.div_eq_of_lt hlt]

private theorem mem_blocksAt (n l : ℕ) (b : Block) :
    b ∈ blocksAt n l ↔ b.1 = l ∧ startRank n l ≤ b.2 ∧ b.2 < frontierRank n l := by
  have hle := (rank_bounds n l).1
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, ei⟩ := List.mem_range'.mp hk
    simp only [Nat.one_mul] at ei
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, hlo, hhi⟩
    exact List.mem_map.mpr ⟨b.2, List.mem_range'.mpr ⟨b.2-startRank n b.1, by omega, by omega⟩, by simp⟩

private theorem contains_iff (b : Block) (a : ℕ) :
    Contains b a ↔ b.2 * size b.1 ≤ a ∧ a < (b.2+1) * size b.1 := by
  unfold Contains
  rw [← Nat.le_div_iff_mul_le (size_pos b.1), ← Nat.div_lt_iff_lt_mul (size_pos b.1)]
  omega

private theorem level_cover (n l a : ℕ) :
    (∃ b ∈ blocksAt n l, Contains b a) ↔ frontier n (l+1) ≤ a ∧ a < frontier n l := by
  rw [frontier_next]
  change (∃ b ∈ blocksAt n l, Contains b a) ↔
    startRank n l * size l ≤ a ∧ a < frontierRank n l * size l
  rw [← Nat.le_div_iff_mul_le (size_pos l), ← Nat.div_lt_iff_lt_mul (size_pos l)]
  constructor
  · rintro ⟨b, hb, hit⟩
    obtain ⟨hl, start, stop⟩ := (mem_blocksAt n l b).mp hb
    unfold Contains at hit
    rw [hl] at hit
    rw [hit]
    exact ⟨start,stop⟩
  · rintro ⟨start, stop⟩
    exact ⟨(l, a / size l), (mem_blocksAt n l _).mpr ⟨rfl,start,stop⟩, rfl⟩

private theorem level_unique (n l a : ℕ) (b c : Block)
    (hb : b ∈ blocksAt n l) (hc : c ∈ blocksAt n l)
    (bHit : Contains b a) (cHit : Contains c a) : b = c := by
  have bl := ((mem_blocksAt n l b).mp hb).1
  have cl := ((mem_blocksAt n l c).mp hc).1
  unfold Contains at bHit cHit
  rw [bl] at bHit
  rw [cl] at cHit
  exact Prod.ext (bl.trans cl.symm) (bHit.symm.trans cHit)

private theorem coverFrom_cover (n f l a : ℕ) :
    (∃ b ∈ coverFrom n f l, Contains b a) ↔ frontier n (l+f) ≤ a ∧ a < frontier n l := by
  induction f generalizing l with
  | zero => simp [coverFrom]
  | succ f ih =>
    simp only [coverFrom, List.mem_append, or_and_right, exists_or, level_cover, ih]
    have lower := frontier_range_le n (l+1) f
    have higher := frontier_step_le n l
    have eq : l+(f+1) = l+1+f := by omega
    rw [eq]
    omega

private theorem coverFrom_unique (n f l a : ℕ) (b c : Block)
    (hb : b ∈ coverFrom n f l) (hc : c ∈ coverFrom n f l)
    (bHit : Contains b a) (cHit : Contains c a) : b = c := by
  induction f generalizing l with
  | zero => simp [coverFrom] at hb
  | succ f ih =>
    simp only [coverFrom, List.mem_append] at hb hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact level_unique n l a b c hb hc bHit cHit
    · have h₁ := (level_cover n l a).mp ⟨b,hb,bHit⟩
      have h₂ := (coverFrom_cover n f (l+1) a).mp ⟨c,hc,cHit⟩
      omega
    · have h₁ := (level_cover n l a).mp ⟨c,hc,cHit⟩
      have h₂ := (coverFrom_cover n f (l+1) a).mp ⟨b,hb,bHit⟩
      omega
    · exact ih _ hb hc

private theorem coverFrom_length (n f l : ℕ) :
    (coverFrom n f l).length ≤ 3*f + (if l = 0 then 2 else 0) := by
  induction f generalizing l with
  | zero => simp [coverFrom]
  | succ f ih =>
    have cur := (rank_bounds n l).2
    have rest := ih (l+1)
    simp only [coverFrom, blocksAt, List.length_append, List.length_map, List.length_range'] at rest ⊢
    cases l <;> simp only [Nat.succ_ne_zero, if_false, if_true] at cur rest ⊢ <;> omega

private theorem cover_exact (n a : ℕ) : (∃ b ∈ cover n, Contains b a) ↔ a < n := by
  simpa [cover, frontier_zero, frontier_final] using
    coverFrom_cover n (Nat.clog 2 (n+1)) 0 a

private theorem cover_unique (n a : ℕ) (b c : Block) (hb : b ∈ cover n) (hc : c ∈ cover n)
    (bHit : Contains b a) (cHit : Contains c a) : b = c :=
  coverFrom_unique n _ 0 a b c hb hc bHit cHit

private theorem cover_length (n : ℕ) : (cover n).length ≤ 3 * Nat.clog 2 (n+1) + 2 := by
  simpa [cover] using coverFrom_length n (Nat.clog 2 (n+1)) 0

private theorem coverFrom_mem (n f l : ℕ) (b : Block) :
    b ∈ coverFrom n f l ↔ l ≤ b.1 ∧ b.1 < l+f ∧ b ∈ blocksAt n b.1 := by
  induction f generalizing l with
  | zero => simp [coverFrom]; omega
  | succ f ih =>
    simp only [coverFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨lo,hi,hm⟩)
      · have eq := ((mem_blocksAt n l b).mp h).1
        exact ⟨by omega, by omega, by simpa [eq] using h⟩
      · exact ⟨by omega, by omega, hm⟩
    · rintro ⟨lo,hi,hm⟩
      by_cases eq : b.1 = l
      · exact Or.inl (by simpa [eq] using hm)
      · exact Or.inr ⟨by omega, by omega, hm⟩

private theorem coverFrom_nodup (n f l : ℕ) : (coverFrom n f l).Nodup := by
  induction f generalizing l with
  | zero => simp [coverFrom]
  | succ f ih =>
    simp only [coverFrom, List.nodup_append]
    refine ⟨List.Nodup.map (fun a b eq => congrArg Prod.snd eq) (List.nodup_range' _), ih (l+1), ?_⟩
    intro a ha b hb eq
    have aLevel := ((mem_blocksAt n l a).mp ha).1
    have bLevel := ((coverFrom_mem n f (l+1) b).mp hb).1
    subst b
    omega

private theorem cover_nodup (n : ℕ) : (cover n).Nodup := coverFrom_nodup n _ 0

end DynApproxIdx.Main.DelayedDyadicCover

open scoped BigOperators

namespace DynApproxIdx.Main.DynamicPairedQuery

variable {Id : Type} [DecidableEq Id]

private theorem split_iff (k a b : Nat) :
    a+b ≤ k ↔ ∃ i ≤ k, a ≤ i ∧ b ≤ k-i := by
  constructor
  · intro h
    exact ⟨a,by omega,le_rfl,by omega⟩
  · rintro ⟨i,hki,hai,hbi⟩
    omega

private theorem count_flatten_le {bs : List (Finset Id)}
    {out : Finset Id → List Id} {x : Id} {d : Nat}
    (hd : bs.Pairwise Disjoint)
    (hs : ∀ b ∈ bs, x ∈ out b → x ∈ b)
    (hb : ∀ b ∈ bs, (out b).count x ≤ d) :
    (bs.flatMap out).count x ≤ d := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.count_append]
    have hsep := (List.pairwise_cons.mp hd).1
    by_cases hx : x ∈ b
    · have htail : x ∉ bs.flatMap out := by
        intro ht
        obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp ht
        exact Finset.disjoint_left.mp (hsep c hc) hx (hs c (by simp [hc]) hxc)
      simpa only [List.count_eq_zero_of_not_mem htail,Nat.add_zero] using hb b (by simp)
    · have hhead : x ∉ out b := fun h => hx (hs b (by simp) h)
      rw [List.count_eq_zero_of_not_mem hhead,Nat.zero_add]
      exact ih (List.pairwise_cons.mp hd).2
        (fun c hc => hs c (by simp [hc])) (fun c hc => hb c (by simp [hc]))

private theorem split_report {live : Finset Id} {catalogs : List (Finset Id)} {k head unit d : Nat}
    {left right : Id → Nat} {out : Nat → Finset Id → List Id} {cost : Nat → Finset Id → Nat}
    (hp : Partition live catalogs)
    (hr : ∀ i ≤ k, ∀ b ∈ catalogs,
      StaticMultireport (fun x => left x ≤ i ∧ right x ≤ k-i) b d head unit (out i b) (cost i b)) :
    let hits := live.filter (fun x => left x+right x ≤ k)
    let reports := raw catalogs k out
    reports.dedup.Nodup ∧ reports.dedup.toFinset = hits ∧
      (∀ x, reports.count x ≤ (k+1)*d) ∧
      reports.length ≤ (k+1)*d*hits.card ∧
      ((List.range (k+1)).map (fun i => (catalogs.map (cost i)).sum)).sum ≤
        (k+1)*catalogs.length*head+unit*reports.length := by
  dsimp only
  have hhit (x : Id) : x ∈ raw catalogs k out ↔ x ∈ live ∧ left x+right x≤k := by
    rw [raw,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,ho⟩
      have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
      obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp ho
      obtain ⟨hmem,hm⟩ := (hr i hi' b hb).exactSet x |>.mp hx
      exact ⟨(hp.covers x).mpr ⟨b,hb,hmem⟩,(split_iff k _ _).mpr ⟨i,hi',hm⟩⟩
    · rintro ⟨hl,hm⟩
      obtain ⟨i,hi,hf⟩ := (split_iff k _ _).mp hm
      obtain ⟨b,hb,hmem⟩ := (hp.covers x).mp hl
      exact ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_flatMap.mpr ⟨b,hb,(hr i hi b hb).exactSet x |>.mpr ⟨hmem,hf⟩⟩⟩
  have hsum (bs : List Nat) (hb : ∀ i ∈ bs, i ≤ k) (x : Id) :
      (bs.flatMap (fun i => catalogs.flatMap (out i))).count x ≤ bs.length*d := by
    induction bs with
    | nil => simp
    | cons i bs ih =>
      have ht := ih (fun j hj => hb j (by simp [hj]))
      have hc := count_flatten_le hp.disjoint
        (fun b hb' hx => ((hr i (hb i (by simp)) b hb').exactSet x |>.mp hx).1)
        (fun b hb' => (hr i (hb i (by simp)) b hb').perId x)
      rw [List.flatMap_cons,List.count_append,List.length_cons,Nat.succ_mul]
      omega
  have hcount (x : Id) : (raw catalogs k out).count x ≤ (k+1)*d := by
    simpa [raw] using hsum (List.range (k+1))
      (fun i h => Nat.le_of_lt_succ (List.mem_range.mp h)) x
  have hset : (raw catalogs k out).toFinset = live.filter (fun x => left x+right x≤k) := by
    ext x
    rw [List.mem_toFinset,hhit,Finset.mem_filter]
  have hcost (i : Nat) (hi : i≤k) (bs : List (Finset Id)) (hb : ∀ b∈bs, b∈catalogs) :
      (bs.map (cost i)).sum ≤ bs.length*head+unit*(bs.flatMap (out i)).length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have hc := (hr i hi b (hb b (by simp))).charged
      have htail := ih (fun c hc => hb c (by simp [hc]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
        Nat.succ_mul,Nat.mul_add]
      omega
  have hcosts (bs : List Nat) (hb : ∀ i∈bs, i≤k) :
      (bs.map (fun i => (catalogs.map (cost i)).sum)).sum ≤
        bs.length*(catalogs.length*head)+unit*(bs.flatMap (fun i => catalogs.flatMap (out i))).length := by
    induction bs with
    | nil => simp
    | cons i bs ih =>
      have hc := hcost i (hb i (by simp)) catalogs (fun _ h => h)
      have ht := ih (fun j hj => hb j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
        Nat.succ_mul,Nat.mul_add]
      omega
  have hdset : (raw catalogs k out).dedup.toFinset = (raw catalogs k out).toFinset := by
    ext x
    rw [List.mem_toFinset,List.mem_toFinset,List.mem_dedup]
  refine ⟨List.nodup_dedup _,hdset.trans hset,hcount,?_,?_⟩
  · classical
    have hlength := Multiset.toFinset_sum_count_eq ((raw catalogs k out : List Id) : Multiset Id)
    calc
      (raw catalogs k out).length =
          ∑ a ∈ (raw catalogs k out).toFinset, (raw catalogs k out).count a := by
        simpa using hlength.symm
      _ ≤ ∑ _ ∈ (raw catalogs k out).toFinset, ((k+1)*d) :=
        Finset.sum_le_sum (fun x _ => hcount x)
      _ = (k+1)*d*(live.filter (fun x => left x+right x≤k)).card := by
        simp [hset,Nat.mul_comm]
  · simpa [raw,Nat.mul_assoc] using hcosts (List.range (k+1))
      (fun i h => Nat.le_of_lt_succ (List.mem_range.mp h))

private theorem split_query_charge {catalogs : List (Finset Id)} {k unit : Nat}
    {head : Nat → Nat} {out : Nat → Finset Id → List Id} {cost : Nat → Finset Id → Nat}
    (h : ∀ i ≤ k, ∀ b ∈ catalogs, cost i b ≤ head i + unit*(out i b).length) :
    ((List.range (k+1)).map (fun i => (catalogs.map (cost i)).sum)).sum ≤
      catalogs.length*((List.range (k+1)).map head).sum+unit*(raw catalogs k out).length := by
  have hshards (i : Nat) (hi : i≤k) (bs : List (Finset Id)) (hb : ∀ b∈bs, b∈catalogs) :
      (bs.map (cost i)).sum ≤ bs.length*head i+unit*(bs.flatMap (out i)).length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have hc := h i hi b (hb b (by simp))
      have ht := ih (fun c hc => hb c (by simp [hc]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
        Nat.succ_mul,Nat.mul_add]
      omega
  have hsplit (bs : List Nat) (hb : ∀ i∈bs, i≤k) :
      (bs.map (fun i => (catalogs.map (cost i)).sum)).sum ≤
        catalogs.length*(bs.map head).sum+unit*(bs.flatMap (fun i => catalogs.flatMap (out i))).length := by
    induction bs with
    | nil => simp
    | cons i bs ih =>
      have hc := hshards i (hb i (by simp)) catalogs (fun _ h => h)
      have ht := ih (fun j hj => hb j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
      omega
  exact hsplit (List.range (k+1)) (fun i h => Nat.le_of_lt_succ (List.mem_range.mp h))

end DynApproxIdx.Main.DynamicPairedQuery

namespace DynApproxIdx.Main.DelayedDyadicCover

variable {Id : Type} [DecidableEq Id]

private theorem live_catalog_partition (n : ℕ) (live : Finset Id) (ordinal : Id → ℕ)
    (inserted : ∀ id ∈ live, ordinal id < n) :
    DynamicPairedQuery.Partition live (liveCatalogs n live ordinal) := by
  let shard := fun b : Block => live.filter (fun id => Contains b (ordinal id))
  have separated (bs : List Block) (nd : bs.Nodup) (sub : ∀ b ∈ bs, b ∈ cover n) :
      (bs.map shard).Pairwise Disjoint := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp nd
      have hb := sub b List.mem_cons_self
      have tailSub : ∀ c ∈ bs, c ∈ cover n := fun c hc => sub c (List.mem_cons_of_mem _ hc)
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih htail tailSub⟩
      intro s hs
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
      apply Finset.disjoint_left.mpr
      intro id x y
      have eq := cover_unique n (ordinal id) b c hb (tailSub c hc)
        (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2
      exact hnot (eq.symm ▸ hc)
  refine ⟨?_, separated _ (cover_nodup n) (fun _ h => h)⟩
  intro id
  constructor
  · intro alive
    obtain ⟨b,hb,hinside⟩ := (cover_exact n (ordinal id)).mpr (inserted id alive)
    exact ⟨shard b, List.mem_map.mpr ⟨b,hb,rfl⟩, Finset.mem_filter.mpr ⟨alive,hinside⟩⟩
  · rintro ⟨s,hs,hid⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
    exact (Finset.mem_filter.mp hid).1

private theorem live_catalogs_length (n : ℕ) (live : Finset Id) (ordinal : Id → ℕ) :
    (liveCatalogs n live ordinal).length ≤ 3*Nat.clog 2 (n+1)+2 := by
  simpa [liveCatalogs] using cover_length n

end DynApproxIdx.Main.DelayedDyadicCover

namespace DynApproxIdx.Main.DynamicPairedQuery

open PairedStaticRectangles (Ranks Interval sideHit selected points allValues fixed_split_report)

private theorem crossed_fixed_split
    {catalog : Finset ℕ → StaticShard} {live : Finset ℕ}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ} {k i d rect unit : ℕ}
    (hi : i ≤ k) (hn : (catalog live).ids.Nodup)
    (hsub : ∀ id ∈ live, id ∈ (catalog live).ids)
    (hL : SideContract (catalog live).ids k (catalog live).left left queryL rangeL multL)
    (hR : SideContract (catalog live).ids k (catalog live).right right queryR rangeR multR)
    (hd : multL i*multR (k-i) ≤ d) :
    StaticMultireport (fun id => left id ≤ i ∧ right id ≤ k-i) live d
      (budgetHead queryL queryR rangeL rangeR rect k i) unit
      (crossedOutput catalog k i live) (crossedCost catalog rect unit k i live) := by
  have hr : k-i ≤ k := Nat.sub_le _ _
  let sh := catalog live
  obtain ⟨hcorrect,hcount⟩ := fixed_split_report hn (sh.left.ranks i) (sh.right.ranks (k-i))
    live (sh.left.ranges i) (sh.right.ranges (k-i)) (fun id => left id ≤ i) (fun id => right id ≤ k-i)
    (multL i) (multR (k-i)) (hL.exactSet i hi) (hR.exactSet (k-i) hr)
    (hL.counts i hi) (hR.counts (k-i) hr)
  refine ⟨?_,fun id => (hcount id).trans hd,?_⟩
  · intro id
    exact (hcorrect id).trans ⟨fun h => h.2,fun h => ⟨hsub id h.1,h⟩⟩
  · unfold crossedCost budgetHead
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (hL.lookup i hi) (hR.lookup _ hr))
        (Nat.mul_le_mul_left rect (Nat.mul_le_mul (hL.ranges i hi) (hR.ranges _ hr)))) _

private theorem le_sum_member {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · simp
    · simp only [List.sum_cons]
      exact (ih hm).trans (Nat.le_add_left _ _)

private theorem paired_catalog_report
    {live : Finset ℕ} {catalogs : List (Finset ℕ)} {catalog : Finset ℕ → StaticShard}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ} {k d rect unit : ℕ}
    (hp : Partition live catalogs)
    (hshards : ∀ b ∈ catalogs, (catalog b).ids.Nodup ∧ (∀ id ∈ b, id ∈ (catalog b).ids) ∧
      SideContract (catalog b).ids k (catalog b).left left queryL rangeL multL ∧
      SideContract (catalog b).ids k (catalog b).right right queryR rangeR multR)
    (hd : ∀ i ≤ k, multL i*multR (k-i) ≤ d) :
    let hits := live.filter (fun id => left id+right id ≤ k)
    let reports := raw catalogs k (crossedOutput catalog k)
    reports.dedup.Nodup ∧ reports.dedup.toFinset = hits ∧
      (∀ id, reports.count id ≤ (k+1)*d) ∧
      reports.length ≤ (k+1)*d*hits.card ∧
      ((List.range (k+1)).map (fun i => (catalogs.map (crossedCost catalog rect unit k i)).sum)).sum ≤
        catalogs.length*((List.range (k+1)).map (budgetHead queryL queryR rangeL rangeR rect k)).sum +
          unit*reports.length := by
  let head := budgetHead queryL queryR rangeL rangeR rect k
  have hper (i : ℕ) (hi : i≤k) (b : Finset ℕ) (hb : b∈catalogs) :
      StaticMultireport (fun id => left id ≤ i ∧ right id ≤ k-i) b d (head i) unit
        (crossedOutput catalog k i b) (crossedCost catalog rect unit k i b) := by
    obtain ⟨hn,hsub,hL,hR⟩ := hshards b hb
    exact crossed_fixed_split hi hn hsub hL hR (hd i hi)
  let sumHead := ((List.range (k+1)).map head).sum
  have hfixed (i : ℕ) (hi : i≤k) (b : Finset ℕ) (hb : b∈catalogs) :
      StaticMultireport (fun id => left id ≤ i ∧ right id ≤ k-i) b d sumHead unit
        (crossedOutput catalog k i b) (crossedCost catalog rect unit k i b) := by
    have ha := hper i hi b hb
    have hi' : i ∈ List.range (k+1) := List.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hmem : head i ∈ (List.range (k+1)).map head := List.mem_map.mpr ⟨i,hi',rfl⟩
    exact ⟨ha.exactSet,ha.perId,ha.charged.trans (Nat.add_le_add_right (le_sum_member hmem) _)⟩
  obtain ⟨hn,hset,hcount,hlen,_⟩ := split_report hp hfixed
  exact ⟨hn,hset,hcount,hlen,split_query_charge (fun i hi b hb => (hper i hi b hb).charged)⟩

private theorem oracle_all_values_perm {pts : List PairedStaticRectangles.Point} {live : Finset ℕ}
    {qa qb : List Interval} {report : Interval → Interval → List ℕ}
    (h : ∀ a ∈ qa, ∀ b ∈ qb, (report a b).Nodup ∧
      ∀ j, j ∈ report a b ↔ j ∈ inRect pts
        (PairedStaticRectangles.livePoints pts (live : Set ℕ)) a.1 a.2 b.1 b.2) :
    (oracleLabels pts qa qb report).Perm (allValues pts live qa qb) := by
  unfold oracleLabels allValues
  apply List.Perm.flatMap_left qa
  intro a ha
  apply List.Perm.flatMap_left qb
  intro b hb
  obtain ⟨huniq, hrect⟩ := h a ha b hb
  exact PairedStaticRectangles.oracle_labels_perm pts live a b _ huniq hrect

private theorem crossed_oracle_raw_perm {catalogs : List (Finset ℕ)} {catalog : Finset ℕ → StaticShard}
    {report : ℕ → Finset ℕ → Interval → Interval → List ℕ} {k : ℕ}
    (h : ∀ i ≤ k, ∀ b ∈ catalogs,
      let sh := catalog b
      let pts := points sh.ids (sh.left.ranks i) (sh.right.ranks (k-i))
      ∀ l ∈ sh.left.ranges i, ∀ r ∈ sh.right.ranges (k-i), (report i b l r).Nodup ∧
        ∀ j, j ∈ report i b l r ↔ j ∈ inRect pts
          (PairedStaticRectangles.livePoints pts (b : Set ℕ)) l.1 l.2 r.1 r.2) :
    (raw catalogs k (crossedOracleOutput catalog report k)).Perm
      (raw catalogs k (crossedOutput catalog k)) := by
  unfold raw
  apply List.Perm.flatMap_left (List.range (k+1))
  intro i hi
  apply List.Perm.flatMap_left catalogs
  intro b hb
  exact oracle_all_values_perm (h i (Nat.le_of_lt_succ (List.mem_range.mp hi)) b hb)

end DynApproxIdx.Main.DynamicPairedQuery

namespace DynApproxIdx.Main.DynamicPairedQuery

open DelayedDyadicCover (liveCatalogs live_catalog_partition live_catalogs_length)

private theorem paired_catalog_report_of_cover
    {n k d rect unit : ℕ} {live : Finset ℕ} {ordinal : ℕ → ℕ}
    {catalog : Finset ℕ → StaticShard}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ}
    (inserted : ∀ id ∈ live, ordinal id < n)
    (hshards : ∀ b ∈ liveCatalogs n live ordinal,
      (catalog b).ids.Nodup ∧ (∀ id ∈ b, id ∈ (catalog b).ids) ∧
      SideContract (catalog b).ids k (catalog b).left left queryL rangeL multL ∧
      SideContract (catalog b).ids k (catalog b).right right queryR rangeR multR)
    (hd : ∀ i ≤ k, multL i*multR (k-i) ≤ d) :
    let catalogs := liveCatalogs n live ordinal
    let hits := live.filter (fun id => left id+right id ≤ k)
    let reports := raw catalogs k (crossedOutput catalog k)
    reports.dedup.Nodup ∧ reports.dedup.toFinset = hits ∧
      (∀ id, reports.count id ≤ (k+1)*d) ∧
      reports.length ≤ (k+1)*d*hits.card ∧
      ((List.range (k+1)).map (fun i => (catalogs.map (crossedCost catalog rect unit k i)).sum)).sum ≤
        (3*Nat.clog 2 (n+1)+2)*((List.range (k+1)).map (budgetHead queryL queryR rangeL rangeR rect k)).sum +
          unit*reports.length := by
  obtain ⟨hn,hset,hcounts,hlen,hcost⟩ :=
    paired_catalog_report (rect:=rect) (unit:=unit) (live_catalog_partition n live ordinal inserted) hshards hd
  refine ⟨hn,hset,hcounts,hlen,hcost.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (live_catalogs_length n live ordinal)) _

end DynApproxIdx.Main.DynamicPairedQuery

open DynApproxIdx.Main DynApproxIdx.Main.DynamicPairedQuery
open DynApproxIdx.Main.PairedStaticRectangles (Interval points livePoints)
open DynApproxIdx.Main.DelayedDyadicCover (liveCatalogs)

theorem solution
    {n k d rect unit : ℕ} {live : Finset ℕ} {ordinal : ℕ → ℕ}
    {catalog : Finset ℕ → StaticShard}
    {report : ℕ → Finset ℕ → Interval → Interval → List ℕ}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ}
    (inserted : ∀ id ∈ live, ordinal id < n)
    (hshards : ∀ b ∈ liveCatalogs n live ordinal,
      (catalog b).ids.Nodup ∧ (∀ id ∈ b, id ∈ (catalog b).ids) ∧
      SideContract (catalog b).ids k (catalog b).left left queryL rangeL multL ∧
      SideContract (catalog b).ids k (catalog b).right right queryR rangeR multR)
    (hd : ∀ i ≤ k, multL i * multR (k-i) ≤ d)
    (horacle : ∀ i ≤ k, ∀ b ∈ liveCatalogs n live ordinal,
      let sh := catalog b
      let pts := points sh.ids (sh.left.ranks i) (sh.right.ranks (k-i))
      ∀ l ∈ sh.left.ranges i, ∀ r ∈ sh.right.ranges (k-i), (report i b l r).Nodup ∧
        ∀ j, j ∈ report i b l r ↔ j ∈ inRect pts
          (livePoints pts (b : Set ℕ)) l.1 l.2 r.1 r.2) :
    let catalogs := liveCatalogs n live ordinal
    let hits := live.filter (fun id => left id + right id ≤ k)
    let oracle := raw catalogs k (crossedOracleOutput catalog report k)
    let actualCost := fun i b =>
      let sh := catalog b
      sh.left.lookup i + sh.right.lookup (k-i) +
        rect * ((sh.left.ranges i).length * (sh.right.ranges (k-i)).length) +
        unit * (crossedOracleOutput catalog report k i b).length
    oracle.Perm (raw catalogs k (crossedOutput catalog k)) ∧
      oracle.dedup.Nodup ∧ oracle.dedup.toFinset = hits ∧
      (∀ id, oracle.count id ≤ (k+1)*d) ∧
      oracle.length ≤ (k+1)*d*hits.card ∧
      ((List.range (k+1)).map (fun i => (catalogs.map (actualCost i)).sum)).sum ≤
        (3*Nat.clog 2 (n+1)+2)*((List.range (k+1)).map
          (budgetHead queryL queryR rangeL rangeR rect k)).sum + unit*oracle.length := by
  dsimp only
  have hp := crossed_oracle_raw_perm horacle
  obtain ⟨_, hset, hcount, hlen, hcharge⟩ :=
    paired_catalog_report_of_cover (rect := rect) (unit := unit) inserted hshards hd
  have hset' : (raw (liveCatalogs n live ordinal) k
      (crossedOracleOutput catalog report k)).dedup.toFinset =
      live.filter (fun id => left id + right id ≤ k) := by
    rw [← hset]
    ext id
    exact (List.mem_toFinset.trans hp.dedup.mem_iff).trans List.mem_toFinset.symm
  refine ⟨hp, List.nodup_dedup _, hset', ?_, hp.length_eq.trans_le hlen, ?_⟩
  · intro id
    rw [hp.count_eq]
    exact hcount id
  · rw [hp.length_eq]
    apply le_trans _ hcharge
    apply le_of_eq
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hi' : i ≤ k := Nat.le_of_lt_succ (List.mem_range.mp hi)
    have hlen' : (crossedOracleOutput catalog report k i b).length =
        (crossedOutput catalog k i b).length :=
      (oracle_all_values_perm (horacle i hi' b hb)).length_eq
    simp only [crossedCost, hlen']
