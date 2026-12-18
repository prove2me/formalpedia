-- Prove2me | solution 1 for DynApproxIdx.Main.anchor_catalog_edit
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:44:50.654517+00:00
-- url     : https://prove2.me/submissions/76bd2ffe-27bb-4077-8a3d-e72b27c12ca3

import Definitions.hex_bf.hex_33.Def_DynApproxIdx_Main_AnchorMaintenance

namespace DynApproxIdx.Main.NativeAnchorCatalogPatch.CatalogSplice

variable {Row Record : Type}

private theorem take_append_congr {α : Type} {reach : ℕ} {u v : List α}
    (pre : List α) (h : u.take reach = v.take reach) :
    (pre ++ u).take reach = (pre ++ v).take reach := by
  rw [List.take_append, List.take_append]
  have hv := congrArg (List.take (reach - pre.length)) h
  simpa [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)] using
    congrArg (List.append (pre.take reach)) hv

private theorem takeLast_append_congr {reach : ℕ} {u v : List Row}
    (post : List Row) (h : takeLast u reach = takeLast v reach) :
    takeLast (u ++ post) reach = takeLast (v ++ post) reach := by
  have ht : u.reverse.take reach = v.reverse.take reach := by
    simpa [takeLast] using congrArg List.reverse h
  simpa [takeLast] using congrArg List.reverse
    (take_append_congr post.reverse ht)

private theorem chunk_congr_context (emit : Emit Row Record) (reach : ℕ) (rs : List Row)
    {past past' future future' : List Row}
    (hp : takeLast past reach = takeLast past' reach)
    (hf : future.take reach = future'.take reach) :
    chunk emit reach past rs future = chunk emit reach past' rs future' := by
  induction rs generalizing past past' with
  | nil => rfl
  | cons row rows ih =>
    simp only [chunk]
    rw [ih (takeLast_append_congr [row] hp)]
    simp only [hp, take_append_congr rows hf]

private theorem chunk_append (emit : Emit Row Record) (reach : ℕ) (past front back future : List Row) :
    chunk emit reach past (front ++ back) future =
      chunk emit reach past front (back ++ future) ++
        chunk emit reach (past ++ front) back future := by
  induction front generalizing past with
  | nil => simp [chunk]
  | cons row rows ih =>
    simp only [List.cons_append, chunk]
    rw [ih]
    simp [List.append_assoc]

private theorem takeLast_trim (rows : List Row) (reach : ℕ) :
    takeLast (takeLast rows reach) reach = takeLast rows reach := by
  simp [takeLast, List.take_take]

private theorem takeLast_append_of_le (before after : List Row) {reach : ℕ}
    (h : reach ≤ after.length) :
    takeLast (before ++ after) reach = takeLast after reach := by
  have hr : reach ≤ after.reverse.length := by simpa using h
  simp only [takeLast, List.reverse_append, List.take_append_of_le_length hr]

private theorem chunk_length_le (emit : Emit Row Record) (reach limit : ℕ)
    (bounded : ∀ a row b, (emit a row b).length ≤ limit) (past rs future : List Row) :
    (chunk emit reach past rs future).length ≤ rs.length * limit := by
  induction rs generalizing past with
  | nil => simp [chunk]
  | cons row rows ih =>
    simp only [chunk, List.length_append, List.length_cons, Nat.add_mul]
    have hrow := bounded (takeLast past reach) row ((rows ++ future).take reach)
    have hrest := ih (past ++ [row])
    omega

private theorem refresh_eq_bands (emit : Emit Row Record) (reach : ℕ) (pre replacement post : List Row) :
    refresh emit reach pre replacement post =
      refreshFromBands emit reach (pre.reverse.take (2 * reach)) replacement
        (post.take (2 * reach)) := by
  have hlen : reach ≤ 2 * reach := by omega
  have hsub : 2 * reach - reach = reach := by omega
  have hcut : pre.length - (pre.length - reach) = min reach pre.length := by omega
  have hcontext : (pre.take (pre.length - reach)).reverse = pre.reverse.drop reach := by
    rw [List.reverse_take, hcut, ← List.length_reverse (as := pre)]
    exact List.drop_eq_drop_min.symm
  simp only [refresh, refreshFromBands, takeLast, hcontext, List.drop_take, List.take_take,
    Nat.min_eq_left hlen, hsub, min_self]
  rw [List.take_reverse, List.reverse_reverse]

private theorem chunk_splice_refresh (emit : Emit Row Record) (reach limit : ℕ)
    (bounded : ∀ a row b, (emit a row b).length ≤ limit) (pre removed inserted post : List Row) :
    ∃ stableLeft stableRight : List Record,
      chunk emit reach [] (pre ++ removed ++ post) [] =
        stableLeft ++ refresh emit reach pre removed post ++ stableRight ∧
      chunk emit reach [] (pre ++ inserted ++ post) [] =
        stableLeft ++ refresh emit reach pre inserted post ++ stableRight ∧
      (refresh emit reach pre removed post).length ≤
        (removed.length + 2 * reach) * limit ∧
      (refresh emit reach pre inserted post).length ≤
        (inserted.length + 2 * reach) * limit ∧
      stableLeft = chunk emit reach [] (pre.take (pre.length - reach)) (pre.drop (pre.length - reach)) ∧
      stableRight = chunk emit reach (post.take reach) (post.drop reach) [] := by
  let cut := pre.length - reach
  let a := pre.take cut
  let b := pre.drop cut
  let c := post.take reach
  let d := post.drop reach
  let stableLeft := chunk emit reach [] a b
  let stableRight := chunk emit reach c d []
  have hab : a ++ b = pre := List.take_append_drop ..
  have hcd : c ++ d = post := List.take_append_drop ..
  have hleft : a = [] ∨ reach ≤ b.length := by
    by_cases h : pre.length ≤ reach
    · exact Or.inl (by simp [a, cut, Nat.sub_eq_zero_of_le h])
    · right
      simp [b, cut]
      omega
  have hright : d = [] ∨ reach ≤ c.length := by
    by_cases h : post.length ≤ reach
    · exact Or.inl (by simp [d, List.drop_eq_nil_iff, h])
    · right
      simp [c]
      omega
  have hc : ∀ replacement : List Row,
      chunk emit reach [] (pre ++ replacement ++ post) [] =
        stableLeft ++ refresh emit reach pre replacement post ++ stableRight := by
    intro replacement
    let m := b ++ replacement ++ c
    have shape : pre ++ replacement ++ post = a ++ m ++ d := by
      rw [← hab, ← hcd]
      simp [m, List.append_assoc]
    have first : chunk emit reach [] a (m ++ d) = stableLeft := by
      rcases hleft with he | hle
      · simp [stableLeft, he, chunk]
      · unfold stableLeft
        apply chunk_congr_context emit reach a rfl
        simpa [m, List.append_assoc] using
          (List.take_append_of_le_length (l₂ := replacement ++ c ++ d) hle)
    have middle : chunk emit reach a m d = refresh emit reach pre replacement post := by
      change chunk emit reach a m d =
        chunk emit reach (takeLast a reach) m (d.take reach)
      apply chunk_congr_context emit reach m
      · exact (takeLast_trim a reach).symm
      · simp [List.take_take]
    have last : chunk emit reach (a ++ m) d [] = stableRight := by
      rcases hright with he | hle
      · simp [stableRight, he, chunk]
      · unfold stableRight
        apply chunk_congr_context emit reach d _ rfl
        simpa [m, List.append_assoc] using
          (takeLast_append_of_le (a ++ b ++ replacement) c hle)
    rw [shape, chunk_append, chunk_append]
    simp [List.append_assoc, first, middle, last]
  have hsize : ∀ replacement : List Row, (refresh emit reach pre replacement post).length ≤
      (replacement.length + 2 * reach) * limit := by
    intro replacement
    have hbound : (b ++ replacement ++ c).length ≤ replacement.length + 2 * reach := by
      have hb : b.length ≤ reach := by simp [b, cut]; omega
      have hcc : c.length ≤ reach := List.length_take_le reach post
      simp only [List.length_append]
      change b.length + replacement.length + c.length ≤ replacement.length + 2 * reach
      omega
    exact (chunk_length_le emit reach limit bounded (takeLast a reach) _ (d.take reach)).trans
      (Nat.mul_le_mul_right _ hbound)
  exact ⟨stableLeft, stableRight, hc removed, hc inserted, hsize removed, hsize inserted,rfl,rfl⟩

end DynApproxIdx.Main.NativeAnchorCatalogPatch.CatalogSplice

namespace DynApproxIdx.Main.NativeAnchorCatalogPatch.Indexed

open AnchorCatalog (offsets)
open CatalogSplice (chunk refresh refreshFromBands)
open IndexedAnchorRows (NumericRow)

private theorem rowRecords_length_le (alpha : ℕ) (a : List Row) (r : Row) (b : List Row) :
    (rowRecords alpha a r b).length ≤ 2 * (alpha + 1) := by
  simp only [rowRecords, offsets, List.length_map, List.length_append, List.length_range]
  have h₁ := Nat.min_le_right r.item.1 (alpha + 1)
  have h₂ := Nat.min_le_right (r.item.1 - min r.item.1 (alpha + 1)) (alpha + 1)
  omega

private theorem chunk_owner (alpha reach : ℕ) (rows : List Row) {past future : List Row} {r : Record}
    (h : r ∈ chunk (rowRecords alpha) reach past rows future) : r.key.1 ∈ rows.map Row.id := by
  induction rows generalizing past with
  | nil => simp [chunk] at h
  | cons a as ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      rw [← hi]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
end DynApproxIdx.Main.NativeAnchorCatalogPatch.Indexed
namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed
open NativeAnchorCatalogPatch.CatalogSplice

private theorem offsets_unique (n a : ℕ) : (AnchorCatalog.offsets n a).Nodup := by
  unfold AnchorCatalog.offsets
  dsimp
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_range, List.Nodup.map (by intro x y h; exact Nat.add_left_cancel h) List.nodup_range, ?_⟩
  intro i hi hj
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  omega

private theorem unique (alpha reach : ℕ) (rows : List Row) (past future : List Row)
    (hu : (rows.map Row.id).Nodup) :
    ((chunk (rowRecords alpha) reach past rows future).map key).Nodup := by
  induction rows generalizing past with
  | nil => simp [chunk]
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at hu
    rw [chunk,List.map_append,List.nodup_append']
    refine ⟨?_,ih _ hu.2,?_⟩
    · simp only [rowRecords, List.map_map]
      apply List.Nodup.map _ (offsets_unique _ _)
      intro i j eq
      exact (Nat.pair_eq_pair.mp eq).2
    · intro i hi hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hj
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
      have ho := chunk_owner alpha reach _ hb
      have eq : b.key.1 = r.id := (Nat.pair_eq_pair.mp he).1
      exact hu.1 (eq ▸ ho)

private theorem mem_keys {i : ℕ} {rs : List Record} : i ∈ keys rs ↔ i ∈ rs.map key :=
  List.mem_toFinset

private theorem stable (l m r : List Record) (hu : ((l ++ m ++ r).map key).Nodup) :
    keys (l ++ m ++ r) \ keys m = keys l ∪ keys r ∧ Disjoint (keys m) (keys l ∪ keys r) := by
  simp only [List.map_append, List.nodup_append'] at hu
  have hd : Disjoint (keys m) (keys l ∪ keys r) := by
    apply Finset.disjoint_left.mpr
    intro i him h
    rw [mem_keys] at him
    rcases Finset.mem_union.mp h with hl|hr
    · exact hu.1.2.2 (mem_keys.mp hl) him
    · exact hu.2.2 (List.mem_append_right _ him) (mem_keys.mp hr)
  refine ⟨?_, hd⟩
  ext i
  have : i ∈ keys m → i ∉ keys l ∪ keys r := fun hi => Finset.disjoint_left.mp hd hi
  simp only [Finset.mem_sdiff,Finset.mem_union,mem_keys,List.map_append,List.mem_append] at *
  tauto

private theorem patch (alpha reach : ℕ) (pre old new post : List Row)
    (hOld : ((pre ++ old ++ post).map Row.id).Nodup)
    (hNew : ((pre ++ new ++ post).map Row.id).Nodup) :
    let before := records alpha reach (pre ++ old ++ post)
    let after := records alpha reach (pre ++ new ++ post)
    let erase := keys (affected alpha reach pre old post)
    let add := keys (affected alpha reach pre new post)
    erase ⊆ keys before ∧
    Disjoint add (keys before \ erase) ∧
    keys after = (keys before \ erase) ∪ add ∧
    (∀ r ∈ before, key r ∉ erase → r ∈ after) ∧
    erase.card ≤ (old.length + 2 * reach) * (2 * (alpha + 1)) ∧
    add.card ≤ (new.length + 2 * reach) * (2 * (alpha + 1)) ∧
    (before.map key).Nodup ∧ (after.map key).Nodup := by
  have u := unique alpha reach _ [] [] hOld
  have v := unique alpha reach _ [] [] hNew
  obtain ⟨l,r,ho,hn,bo,bn,_,_⟩ := chunk_splice_refresh (rowRecords alpha) reach _ (rowRecords_length_le alpha) pre old new post
  rw [refresh_eq_bands] at ho bo
  rw [refresh_eq_bands] at hn bn
  dsimp only [records,affected,changed]
  rw [ho,hn]
  rw [ho] at u
  rw [hn] at v
  obtain ⟨eqo,_⟩ := stable _ _ _ u
  obtain ⟨eqn,hd⟩ := stable _ _ _ v
  rw [eqo]
  refine ⟨?_,hd,?_,?_,?_,?_,u,v⟩
  · intro i hi
    simp only [mem_keys,List.map_append,List.mem_append] at *
    tauto
  · ext i
    simp only [Finset.mem_union,mem_keys,List.map_append,List.mem_append]
    tauto
  · intro a ha hk
    simp only [List.mem_append] at ha ⊢
    rcases ha with (h|h)|h
    · exact Or.inl (Or.inl h)
    · exact (hk (mem_keys.mpr (List.mem_map_of_mem h))).elim
    · exact Or.inr h
  · exact (List.toFinset_card_le _).trans (by rw [List.length_map];exact bo)
  · exact (List.toFinset_card_le _).trans (by rw [List.length_map];exact bn)

private theorem width_append (a b : List Row) : widths (a ++ b) = widths a + widths b := by
  simp [widths, IndexedAnchorRows.weight]

private theorem wtake (a : List Row) (n : ℕ) : widths (a.take n) ≤ widths a := by
  have := width_append (a.take n) (a.drop n)
  rw [List.take_append_drop] at this
  omega

private theorem wlast (a : List Row) (n : ℕ) : widths (takeLast a n) ≤ widths a := by
  simp only [takeLast,List.take_reverse,List.reverse_reverse]
  have := width_append (a.take (a.length-n)) (a.drop (a.length-n))
  rw [List.take_append_drop] at this
  omega

private theorem locate (alpha reach : ℕ) (past rows future : List Row) (r : Record)
    (hr : r ∈ chunk (rowRecords alpha) reach past rows future) :
    ∃ (front : List Row) (row : Row) (back : List Row),
      past ++ rows ++ future = front ++ [row] ++ back ∧ r.key.1 = row.id ∧
      (let cut := widths front + (r.key.2 + 1) * row.item.2
       r.left ≤ cut ∧ cut + r.right ≤ widths (past ++ rows ++ future)) := by
  induction rows generalizing past with
  | nil => simp [chunk] at hr
  | cons row rows ih =>
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have hi' : i < row.item.1 := by
        simp only [AnchorCatalog.offsets,List.mem_append,List.mem_range,List.mem_map] at hi
        rcases hi with hi|⟨j,hj,rfl⟩ <;> omega
      refine ⟨past,row,rows ++ future,by simp,rfl,?_⟩
      dsimp only
      have eq : widths (past ++ row :: rows ++ future) =
          widths past + row.item.1 * row.item.2 + widths (rows ++ future) := by
        simp [widths,IndexedAnchorRows.weight,Nat.add_assoc]
      rw [eq]
      have mul := Nat.mul_le_mul_right row.item.2 hi'
      have eq' : row.item.1 * row.item.2 =
          (i+1)*row.item.2 + (row.item.1-(i+1))*row.item.2 := by
        rw [← Nat.add_mul,Nat.add_sub_of_le hi']
      have := wtake (rows ++ future) reach
      have := wlast past reach
      constructor <;> omega
    · simpa [List.append_assoc] using ih (past ++ [row]) h

private theorem position (alpha reach : ℕ) (rows : List Row) (r : Record)
    (hr : r ∈ records alpha reach rows) :
    ∃ (front : List Row) (row : Row) (back : List Row),
      rows = front ++ [row] ++ back ∧ r.key.1 = row.id ∧
      (let cut := widths front + (r.key.2 + 1) * row.item.2
       r.left ≤ cut ∧ cut + r.right ≤ widths rows) := by
  simpa using locate alpha reach [] rows [] r hr

private theorem outside (alpha reach : ℕ) (pre old post : List Row) (r : Record)
    (hr : r ∈ records alpha reach (pre ++ old ++ post))
    (hk : key r ∉ keys (affected alpha reach pre old post)) :
    ∃ (front : List Row) (row : Row) (back : List Row),
      pre ++ old ++ post = front ++ [row] ++ back ∧ r.key.1 = row.id ∧
      (let cut := widths front + (r.key.2 + 1) * row.item.2
       cut + r.right ≤ widths pre ∨ widths (pre ++ old) ≤ cut - r.left) := by
  obtain ⟨l,z,ho,_,_,_,hl,hz⟩ := chunk_splice_refresh (rowRecords alpha) reach _ (rowRecords_length_le alpha) pre old old post
  unfold records at hr
  rw [ho,refresh_eq_bands] at hr
  rcases List.mem_append.mp hr with h|h
  · rcases List.mem_append.mp h with h|h
    · rw [hl] at h
      obtain ⟨f,x,b,he,hx,_,hb⟩ := locate _ _ _ _ _ _ h
      simp only [List.nil_append,List.take_append_drop] at he hb
      exact ⟨f,x,b ++ old ++ post,by rw [he]; simp [List.append_assoc],hx,Or.inl hb⟩
    · exact (hk (mem_keys.mpr (List.mem_map_of_mem h))).elim
  · rw [hz] at h
    obtain ⟨f,x,b,he,hx,hf,_⟩ := locate _ _ _ _ _ _ h
    simp only [List.append_nil,List.take_append_drop] at he
    refine ⟨pre ++ old ++ f,x,b,by rw [he]; simp [List.append_assoc],hx,Or.inr ?_⟩
    rw [width_append (pre ++ old) f]
    omega
end DynApproxIdx.Main.AnchorGeometry
namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed

private theorem width_ins (pre old new post : List Row) (T : List ℕ) (p x : ℕ)
    (h : widths (pre ++ old ++ post) = T.length)
    (hd : widths new = widths old + 1) :
    widths (pre ++ new ++ post) = ((Op.ins p x).apply T).length := by
  simp only [width_append,Op.apply,List.length_append,List.length_cons,List.length_drop,List.length_take] at *
  omega

private theorem width_del (pre old new post : List Row) (T : List ℕ) (p : ℕ)
    (h : widths (pre ++ old ++ post) = T.length)
    (hd : widths old = widths new + 1) (hp : p < T.length) :
    widths (pre ++ new ++ post) = ((Op.del p).apply T).length := by
  simp only [width_append,Op.apply,List.length_eraseIdx_of_lt hp] at *
  omega
end DynApproxIdx.Main.AnchorGeometry
namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed

private theorem canonical_at (front : List Row) (row : Row) (back : List Row) (k : Key)
    (hn : ((front ++ [row] ++ back).map Row.id).Nodup) (hk : k.1 = row.id) :
    canonicalCut (front ++ [row] ++ back) k = widths front + (k.2+1)*row.item.2 := by
  have h : (front ++ [row] ++ back).takeWhile (fun a => decide (a.id ≠ k.1)) = front ∧
      (front ++ [row] ++ back).dropWhile (fun a => decide (a.id ≠ k.1)) = row :: back := by
    induction front with
    | nil => simp [hk]
    | cons a front ih =>
      simp only [List.cons_append,List.map_cons,List.nodup_cons] at hn
      have ne : a.id ≠ k.1 := by
        intro he
        exact hn.1 (by simp [he,hk])
      obtain ⟨u,v⟩ := ih hn.2
      simp only [List.cons_append,List.takeWhile,List.dropWhile,decide_eq_true ne,u,v,and_self]
  simp only [canonicalCut,h.1,h.2]
  rfl

private theorem canonical_suffix (pre old new mid : List Row) (row : Row) (back : List Row) (k : Key)
    (ho : ((pre ++ old ++ mid ++ [row] ++ back).map Row.id).Nodup)
    (hn : ((pre ++ new ++ mid ++ [row] ++ back).map Row.id).Nodup) (hk : k.1 = row.id) :
    canonicalCut (pre ++ new ++ mid ++ [row] ++ back) k + widths old =
      canonicalCut (pre ++ old ++ mid ++ [row] ++ back) k + widths new := by
  rw [canonical_at _ _ _ _ hn hk,canonical_at _ _ _ _ ho hk]
  simp only [widths,IndexedAnchorRows.weight,List.map_append,List.sum_append]
  omega

private theorem canonical_prefix (front : List Row) (row : Row) (old new : List Row) (k : Key)
    (ho : ((front ++ [row] ++ old).map Row.id).Nodup)
    (hn : ((front ++ [row] ++ new).map Row.id).Nodup) (hk : k.1 = row.id) :
    canonicalCut (front ++ [row] ++ new) k = canonicalCut (front ++ [row] ++ old) k := by
  rw [canonical_at _ _ _ _ hn hk,canonical_at _ _ _ _ ho hk]

private theorem suffix_shift (pre old new mid : List Row) (row : Row) (back : List Row) (r : Record)
    (ho : ((pre ++ old ++ mid ++ [row] ++ back).map Row.id).Nodup)
    (hn : ((pre ++ new ++ mid ++ [row] ++ back).map Row.id).Nodup) (hk : r.key.1 = row.id)
    (bound : r.left ≤ canonicalCut (pre ++ old ++ mid ++ [row] ++ back) r.key)
    (bound' : r.left ≤ canonicalCut (pre ++ new ++ mid ++ [row] ++ back) r.key) :
    let a := canonicalCut (pre ++ old ++ mid ++ [row] ++ back) r.key
    let b := canonicalCut (pre ++ new ++ mid ++ [row] ++ back) r.key
    (widths new = widths old + 1 →
      b-r.left = a-r.left+1 ∧ b = a+1 ∧ b+r.right = a+r.right+1) ∧
    (widths old = widths new + 1 →
      b-r.left = a-r.left-1 ∧ b = a-1 ∧ b+r.right = a+r.right-1) := by
  have h := canonical_suffix pre old new mid row back r.key ho hn hk
  dsimp only
  omega
end DynApproxIdx.Main.AnchorGeometry
namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed

private theorem canonical_bounds (alpha reach : ℕ) (rows : List Row) (r : Record)
    (hr : r ∈ records alpha reach rows) (hu : (rows.map Row.id).Nodup) :
    r.left ≤ canonicalCut rows r.key ∧ canonicalCut rows r.key + r.right ≤ widths rows := by
  obtain ⟨front,row,back,rfl,hk,h⟩ := position alpha reach rows r hr
  rw [canonical_at front row back r.key hu hk]
  exact h
end DynApproxIdx.Main.AnchorGeometry
namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed NativeAnchorCatalogPatch.CatalogSplice

private theorem survivor_shift (alpha reach : ℕ) (pre old new post : List Row) (r : Record)
    (hr : r ∈ records alpha reach (pre ++ old ++ post))
    (hk : key r ∉ keys (affected alpha reach pre old post))
    (ho : ((pre ++ old ++ post).map Row.id).Nodup)
    (hn : ((pre ++ new ++ post).map Row.id).Nodup) :
    let a := canonicalCut (pre ++ old ++ post) r.key
    let b := canonicalCut (pre ++ new ++ post) r.key
    (a + r.right ≤ widths pre ∧ b = a) ∨
    (widths (pre ++ old) ≤ a-r.left ∧ b + widths old = a + widths new) := by
  obtain ⟨l,z,ho',_,_,_,hl,hz⟩ := chunk_splice_refresh (rowRecords alpha) reach _ (rowRecords_length_le alpha) pre old old post
  unfold records at hr
  rw [ho',refresh_eq_bands] at hr
  dsimp only
  rcases List.mem_append.mp hr with h|h
  · rcases List.mem_append.mp h with h|h
    · rw [hl] at h
      obtain ⟨f,x,b,he,hx,_,hb⟩ := locate _ _ _ _ _ _ h
      simp only [List.nil_append,List.take_append_drop] at he hb
      have eq (m : List Row) (hu : ((pre ++ m ++ post).map Row.id).Nodup) :
          canonicalCut (pre ++ m ++ post) r.key = widths f + (r.key.2+1)*x.item.2 := by
        have hx' : pre ++ m ++ post = f ++ [x] ++ (b ++ m ++ post) := by rw [he];simp [List.append_assoc]
        rw [hx'] at hu ⊢
        exact canonical_at _ _ _ _ hu hx
      rw [eq old ho,eq new hn]
      exact .inl ⟨hb,rfl⟩
    · exact (hk (mem_keys.mpr (List.mem_map_of_mem h))).elim
  · rw [hz] at h
    obtain ⟨f,x,b,he,hx,hf,_⟩ := locate _ _ _ _ _ _ h
    simp only [List.append_nil,List.take_append_drop] at he
    have eq (m : List Row) (hu : ((pre ++ m ++ post).map Row.id).Nodup) :
        canonicalCut (pre ++ m ++ post) r.key = widths (pre ++ m ++ f) + (r.key.2+1)*x.item.2 := by
      have hx' : pre ++ m ++ post = pre ++ m ++ f ++ [x] ++ b := by rw [he];simp [List.append_assoc]
      rw [hx'] at hu ⊢
      exact canonical_at _ _ _ _ hu hx
    rw [eq old ho,eq new hn]
    right
    simp only [width_append]
    omega
end DynApproxIdx.Main.AnchorGeometry

namespace DynApproxIdx.Main.PrivateServiceAssembly
open PMEdits.Main

private theorem beforeEdit (T V : List ℕ) (a b p : ℕ)
    (hab : a ≤ b) (hbp : b ≤ p) (hp : p ≤ T.length) :
    frag T a b = frag (T.take p ++ V) a b := by
  have h : b ≤ (T.take p).length := by simp; omega
  simp only [frag,List.take_drop,Nat.add_sub_of_le hab,List.take_append_of_le_length h,
    List.take_take,Nat.min_eq_left hbp]

private theorem dropPrefix (T V : List ℕ) (p d : ℕ) (hp : p ≤ T.length) :
    (T.take p ++ V).drop (p+d) = V.drop d := by
  have h : (T.take p).length = p := by simp [hp]
  rw [← List.drop_drop,List.drop_append_of_le_length (by omega : p ≤ (T.take p).length),
    List.drop_eq_nil_of_le (by omega : (T.take p).length ≤ p), List.nil_append]

private theorem afterInsert (T : List ℕ) (a b p x : ℕ) (ha : p ≤ a) (hp : p ≤ T.length) :
    frag T a b = frag ((Op.ins p x).apply T) (a+1) (b+1) := by
  have h : ((Op.ins p x).apply T).drop (a+1) = T.drop a := by
    simp only [Op.apply]
    rw [show a+1 = p+(a-p+1) by omega,dropPrefix _ _ _ _ hp,List.drop_succ_cons,
      List.drop_drop,Nat.add_sub_of_le ha]
  simp only [frag,h,Nat.add_sub_add_right]

private theorem afterDelete (T : List ℕ) (a b p : ℕ) (ha : p < a) (hab : a ≤ b)
    (hp : p < T.length) :
    frag T a b = frag ((Op.del p).apply T) (a-1) (b-1) := by
  have h : ((Op.del p).apply T).drop (a-1) = T.drop a := by
    simp only [Op.apply]
    rw [List.eraseIdx_eq_take_drop_succ,show a-1 = p+(a-(p+1)) by omega,
      dropPrefix _ _ _ _ hp.le,List.drop_drop,Nat.add_sub_of_le ha]
  simp only [frag,h,show b-1-(a-1) = b-a by omega]

private theorem transport_ins (D E : Table) (T : List ℕ) (i p x : ℕ) (hb : D.bounds T i)
    (hp : p ≤ T.length)
    (move : (D.hi i ≤ p ∧ E.lo i = D.lo i ∧ E.cut i = D.cut i ∧ E.hi i = D.hi i) ∨
      (p ≤ D.lo i ∧ E.lo i = D.lo i + 1 ∧ E.cut i = D.cut i + 1 ∧ E.hi i = D.hi i + 1)) :
    E.bounds ((Op.ins p x).apply T) i ∧ D.pair T i = E.pair ((Op.ins p x).apply T) i := by
  obtain ⟨l,c,h⟩ := hb
  constructor
  · simp only [Table.bounds,Op.apply,List.length_append,List.length_take,List.length_cons,List.length_drop]
    omega
  · rcases move with ⟨s,a,b,d⟩|⟨s,a,b,d⟩
    · simp only [Table.pair,a,b,d,Op.apply]
      exact congrArg₂ Prod.mk (congrArg List.reverse (beforeEdit T _ _ _ p l (by omega) hp))
        (beforeEdit T _ _ _ p c s hp)
    · simp only [Table.pair,a,b,d]
      exact congrArg₂ Prod.mk (congrArg List.reverse (afterInsert T _ _ p x s hp))
        (afterInsert T _ _ p x (by omega) hp)

private theorem transport_del (D E : Table) (T : List ℕ) (i p : ℕ) (hb : D.bounds T i)
    (hp : p < T.length)
    (move : (D.hi i ≤ p ∧ E.lo i = D.lo i ∧ E.cut i = D.cut i ∧ E.hi i = D.hi i) ∨
      (p < D.lo i ∧ E.lo i = D.lo i - 1 ∧ E.cut i = D.cut i - 1 ∧ E.hi i = D.hi i - 1)) :
    E.bounds ((Op.del p).apply T) i ∧ D.pair T i = E.pair ((Op.del p).apply T) i := by
  obtain ⟨l,c,h⟩ := hb
  constructor
  · simp only [Table.bounds,Op.apply,List.eraseIdx_eq_take_drop_succ,List.length_append,
      List.length_take,List.length_drop]
    omega
  · rcases move with ⟨s,a,b,d⟩|⟨s,a,b,d⟩
    · simp only [Table.pair,a,b,d,Op.apply,List.eraseIdx_eq_take_drop_succ]
      exact congrArg₂ Prod.mk (congrArg List.reverse (beforeEdit T _ _ _ p l (by omega) hp.le))
        (beforeEdit T _ _ _ p c s hp.le)
    · simp only [Table.pair,a,b,d]
      exact congrArg₂ Prod.mk (congrArg List.reverse (afterDelete T _ _ p s l hp))
        (afterDelete T _ _ p (by omega) c hp)
end DynApproxIdx.Main.PrivateServiceAssembly

namespace DynApproxIdx.Main.AnchorMaintenance
open PrivateServiceAssembly NativeAnchorCatalogPatch.Indexed AnchorGeometry

private theorem mem_tagged {R : Repairs} {sets : ℕ → Finset ℕ} {l j : ℕ} :
    Nat.pair l j ∈ R.tagged sets ↔ l ∈ R.levels ∧ j ∈ sets l := by
  simp only [Repairs.tagged, Finset.mem_biUnion, Finset.mem_image, Nat.pair_eq_pair]
  constructor
  · rintro ⟨_,hl,_,hj,rfl,rfl⟩
    exact ⟨hl,hj⟩
  · rintro ⟨hl,hj⟩
    exact ⟨l,hl,j,hj,rfl,rfl⟩

private theorem unpack {R : Repairs} {mid : ℕ → List Row} {i : ℕ} (h : i ∈ R.domain mid) :
    ∃ l ∈ R.levels, ∃ r ∈ R.catalog mid l, i = identifier l r := by
  obtain ⟨l,hl,hj⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j,hkey,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hkey)
  exact ⟨l,hl,r,hr,rfl⟩

private theorem pack {R : Repairs} {mid : ℕ → List Row} {l : ℕ} {r : Record}
    (hl : l ∈ R.levels) (hr : r ∈ R.catalog mid l) : identifier l r ∈ R.domain mid :=
  mem_tagged.mpr ⟨hl,List.mem_toFinset.mpr (List.mem_map_of_mem hr)⟩

private theorem domains {R : Repairs} (uniq : R.Unique) :
    R.erase ⊆ R.domain R.old ∧ Disjoint R.add (R.domain R.old \ R.erase) ∧
    R.domain R.new = (R.domain R.old \ R.erase) ∪ R.add ∧
    R.erase.card + R.add.card ≤ R.limit := by
  have geom (l) (hl : l ∈ R.levels) :=
    AnchorGeometry.patch R.alpha R.reach (R.pre l) (R.old l) (R.new l) (R.post l)
      (uniq l hl).1 (uniq l hl).2
  refine ⟨?_,Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro i hi
    rw [← Nat.pair_unpair i] at hi ⊢
    obtain ⟨l,h⟩ := mem_tagged.mp hi
    exact mem_tagged.mpr ⟨l,(geom _ l).1 h⟩
  · intro i hi keep
    rw [← Nat.pair_unpair i] at hi keep
    obtain ⟨hl,h⟩ := mem_tagged.mp hi
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp keep
    exact Finset.disjoint_left.mp (geom _ hl).2.1 h (Finset.mem_sdiff.mpr
      ⟨(mem_tagged.mp mem).2,fun h' => miss (mem_tagged.mpr ⟨hl,h'⟩)⟩)
  · ext i
    rw [← Nat.pair_unpair i]
    simp only [Repairs.domain,Repairs.add,Repairs.erase,Finset.mem_union,Finset.mem_sdiff,mem_tagged]
    by_cases hl : (Nat.unpair i).1 ∈ R.levels
    · simp only [hl,true_and,Repairs.catalog,Repairs.changed,(geom _ hl).2.2.1,
        Finset.mem_union,Finset.mem_sdiff]
    · simp [hl]
  · have count (mid : ℕ → List Row) :
        (R.tagged (R.changed mid)).card ≤ ∑ l ∈ R.levels, (R.changed mid l).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    refine (Nat.add_le_add (count R.old) (count R.new)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro l hl
    have b := (geom l hl).2.2.2.2
    apply (Nat.add_le_add b.1 b.2.1).trans
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega

private theorem transport {R : Repairs} {D : Table} {T : List ℕ} {o : Op} {X : Fresh}
    {i : ℕ} (valid : o.Valid T) (h : D.bounds T i) (sep : Apart D o i) (old : i ∉ R.add) :
    let E := repair D R X o (o.apply T)
    E.bounds (o.apply T) i ∧ D.pair T i = E.pair (o.apply T) i := by
  cases o with
  | ins p x =>
    apply transport_ins D _ T i p x h valid
    by_cases hp : D.hi i ≤ p
    · exact Or.inl ⟨hp,by simp [repair,old,moved,hp]⟩
    · exact Or.inr ⟨Or.resolve_left sep hp, by simp [repair,old,moved,hp]⟩
  | del p =>
    apply transport_del D _ T i p h valid
    by_cases hp : D.hi i ≤ p
    · exact Or.inl ⟨hp,by simp [repair,old,moved,hp]⟩
    · exact Or.inr ⟨Or.resolve_left sep hp, by simp [repair,old,moved,hp]⟩
  | qry _ _ => exact False.elim sep

private theorem placed_move {R : Repairs} {D : Table} {U : List ℕ} {o : Op} {X : Fresh}
    {l : ℕ} {r : Record} (h : Placed D l r) (sep : Apart D o (identifier l r))
    (old : identifier l r ∉ R.add) : Placed (repair D R X o U) l r := by
  obtain ⟨level,lo,hi⟩ := h
  cases o with
  | ins p x | del p =>
    simp only [Placed,repair,if_neg old,moved,level,true_and]
    split <;> simp only [Apart] at sep <;> omega
  | qry _ _ => exact False.elim sep

private theorem update {R : Repairs} {D : Table} {T : List ℕ} {o : Op} {X : Fresh}
    (uniq : R.Unique) (before : Represents D R R.old T) (valid : o.Valid T)
    (sep : ∀ i ∈ D.live \ R.erase, Apart D o i)
    (fits : X.Fits R (o.apply T)) :
    let E := repair D R X o (o.apply T)
    Patch D E T (o.apply T) R.erase R.add ∧
    Represents E R R.new (o.apply T) ∧ R.erase.card + R.add.card ≤ R.limit := by
  classical
  let E := repair D R X o (o.apply T)
  obtain ⟨sub,fresh,dom,cost⟩ := domains uniq
  rw [← before.1] at sub fresh dom
  have old (i) (h : i ∈ D.live \ R.erase) : i ∉ R.add :=
    fun hi => Finset.disjoint_left.mp fresh hi h
  have new (i) (hi : i ∈ R.add) : E.bounds (o.apply T) i ∧ E.words i = E.pair (o.apply T) i := by
    have mem : i ∈ (D.live \ R.erase) ∪ R.add := Finset.mem_union.mpr (Or.inr hi)
    rw [← dom] at mem
    obtain ⟨l,hl,r,hr,rfl⟩ := unpack mem
    obtain ⟨hleft,hright,lb,ub⟩ := fits _ hl _ hr hi
    simp only [E,Table.bounds,Table.pair,repair,if_pos hi,hleft,hright]
    exact ⟨⟨by omega,by omega,ub⟩,trivial⟩
  have patchOk : Patch D E T (o.apply T) R.erase R.add := by
    refine ⟨sub,fresh,dom,?_,new⟩
    intro i hi
    have h := transport (X:=X) valid (before.2.1 i (Finset.mem_sdiff.mp hi).1).1 (sep i hi) (old i hi)
    exact ⟨h.1,by simp [E,repair,old i hi],by simp [E,repair,old i hi],h.2⟩
  refine ⟨patchOk, ⟨rfl,?_,?_⟩,cost⟩
  · intro i hi
    change i ∈ E.live at hi
    rw [patchOk.domain,Finset.mem_union] at hi
    rcases hi with keep|added
    · obtain ⟨b,_,w,eq⟩ := patchOk.retained i keep
      exact ⟨b,w.trans (((before.2.1 i (Finset.mem_sdiff.mp keep).1).2).trans eq)⟩
    · exact new i added
  · intro l hl r hr
    have mem := pack hl hr
    rw [dom,Finset.mem_union] at mem
    rcases mem with keep|added
    · have orig := (Finset.mem_sdiff.mp keep).1
      rw [before.1] at orig
      obtain ⟨a,ha,b,hb,eq⟩ := unpack orig
      obtain ⟨same,keyEq⟩ := Nat.pair_eq_pair.mp eq
      subst a
      have miss := (Finset.mem_sdiff.mp keep).2
      have g := AnchorGeometry.patch R.alpha R.reach (R.pre l) (R.old l) (R.new l) (R.post l)
        (uniq l hl).1 (uniq l hl).2
      have post := g.2.2.2.1 b hb (fun h => miss (mem_tagged.mpr ⟨hl,by rw [keyEq];exact h⟩))
      have eqr := List.inj_on_of_nodup_map g.2.2.2.2.2.2.2 hr post keyEq
      subst b
      exact placed_move (before.2.2 _ hl _ hb) (sep _ keep) (old _ keep)
    · obtain ⟨left,right,lb,_⟩ := fits _ hl _ hr added
      simp only [Placed,repair,if_pos added,left,right,Nat.sub_add_cancel lb]
      simp [identifier]
end DynApproxIdx.Main.AnchorMaintenance

namespace DynApproxIdx.Main.AnchorMaintenance
open PrivateServiceAssembly NativeAnchorCatalogPatch.Indexed AnchorGeometry
variable {R : Repairs} {D : Table} {T : List ℕ} {o : Op} {X : Fresh}

private theorem Edit.fitted (e : Edit D R X T o) : X.Fits R (o.apply T) := by
  intro l hl r hr
  dsimp only
  intro add
  obtain ⟨a,b,c⟩ := e.fresh l hl r hr add
  obtain ⟨bound,cap⟩ := canonical_bounds R.alpha R.reach (R.rows R.new l) r hr (e.unique l hl).2
  have size : widths (R.rows R.new l) = (o.apply T).length := by
    have pos := e.pivot l hl
    cases o with
    | ins p x => exact width_ins _ _ _ _ T p x (e.size l hl) pos.2.2
    | del p => exact width_del _ _ _ _ T p (e.size l hl) pos.2.2 e.valid
    | qry k P => exact (e.edit k P rfl).elim
  exact ⟨a,b,c.symm ▸ bound, by rw [c,← size];exact cap⟩

private theorem Edit.apart (e : Edit D R X T o) (i : ℕ) (hi : i ∈ D.live \ R.erase) : Apart D o i := by
  obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hi
  rw [e.before.1] at mem
  obtain ⟨l,hl,r,hr,rfl⟩ := unpack mem
  obtain ⟨front,row,back,shape,keyEq,out⟩ :=
    outside R.alpha R.reach (R.pre l) (R.old l) (R.post l) r hr
      (fun h => miss (mem_tagged.mpr ⟨hl,h⟩))
  have center := e.centers l hl r hr
  have uniq := (e.unique l hl).1
  unfold Repairs.rows at center
  rw [shape] at center uniq
  rw [canonical_at _ _ _ _ uniq keyEq] at center
  obtain ⟨_,lo,high⟩ := e.before.2.2 l hl r hr
  have pos := e.pivot l hl
  dsimp only at out
  cases o <;> simp only [Aligned,Apart] at pos ⊢ <;> omega

private theorem local_update (e : Edit D R X T o) :
    let E := repair D R X o (o.apply T)
    Patch D E T (o.apply T) R.erase R.add ∧
    Represents E R R.new (o.apply T) ∧ R.erase.card + R.add.card ≤ R.limit :=
  update e.unique e.before e.valid e.apart e.fitted
end DynApproxIdx.Main.AnchorMaintenance

namespace DynApproxIdx.Main.AnchorMaintenance
open PrivateServiceAssembly NativeAnchorCatalogPatch.Indexed AnchorGeometry
variable {R : Repairs} {D : Table} {T : List ℕ} {o : Op} {X : Fresh}

private theorem Edit.canonical (e : Edit D R X T o) : Canonical (repair D R X o (o.apply T)) R R.new := by
  intro l hl r hr
  by_cases add : identifier l r ∈ R.add
  · simp only [repair, if_pos add]
    exact (e.fresh _ hl _ hr add).2.2
  obtain ⟨ho,hn⟩ := e.unique l hl
  have g := AnchorGeometry.patch R.alpha R.reach (R.pre l) (R.old l) (R.new l) (R.post l) ho hn
  have keyMem : key r ∈ keys (R.catalog R.new l) := List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  have miss : key r ∉ R.changed R.new l := fun m => add (mem_tagged.mpr ⟨hl,m⟩)
  unfold Repairs.catalog at keyMem
  rw [g.2.2.1,Finset.mem_union] at keyMem
  obtain ⟨old,keep⟩ := Finset.mem_sdiff.mp (keyMem.resolve_right miss)
  obtain ⟨s,hs,k⟩ := List.mem_map.mp (mem_keys.mp old)
  have next := g.2.2.2.1 s hs (fun eq => keep (k ▸ eq))
  have same := List.inj_on_of_nodup_map g.2.2.2.2.2.2.2 next hr k
  subst s
  have sh := survivor_shift R.alpha R.reach (R.pre l) (R.old l) (R.new l) (R.post l) r hs keep ho hn
  have center := e.centers l hl r hs
  have positive := e.nonemptyLeft l hl r hs
  obtain ⟨_,left,right⟩ := e.before.2.2 l hl r hs
  have pos := e.pivot l hl
  dsimp only at sh
  simp only [repair,if_neg add,Repairs.rows] at center ⊢
  cases o with
  | ins p x | del p =>
    simp only [Aligned,moved] at pos ⊢
    split <;> omega
  | qry κ P => exact (e.edit κ P rfl).elim
end DynApproxIdx.Main.AnchorMaintenance


open DynApproxIdx.Main

theorem solution {D : PrivateServiceAssembly.Table} {R : AnchorMaintenance.Repairs}
    {X : AnchorMaintenance.Fresh} {T : List ℕ} {o : Op}
    (e : AnchorMaintenance.Edit D R X T o) :
    let E := AnchorMaintenance.repair D R X o (o.apply T)
    PrivateServiceAssembly.Patch D E T (o.apply T) R.erase R.add ∧
    AnchorMaintenance.Represents E R R.new (o.apply T) ∧
    AnchorMaintenance.Canonical E R R.new ∧
    R.erase.card + R.add.card ≤ R.limit := by
  obtain ⟨patch,rep,cost⟩ := AnchorMaintenance.local_update e
  exact ⟨patch,rep,e.canonical,cost⟩
