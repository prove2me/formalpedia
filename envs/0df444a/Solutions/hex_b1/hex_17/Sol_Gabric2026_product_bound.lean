-- Prove2me | solution 1 for Gabric2026.product_bound
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:18.049241+00:00
-- url     : https://prove2.me/submissions/03f8642d-e326-4b6c-a16b-13cfa2b3997b

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

section
variable {α : Type*} [DecidableEq α] {u w : List α}

private theorem memPal : u ∈ palFactors w ↔ u <:+: w ∧ u ≠ [] ∧ u.reverse = u := by
  simp only [palFactors, factors, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap,
    List.mem_inits, List.mem_tails, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩

private theorem palMono (h : u <:+: w) : palFactors u ⊆ palFactors w := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := memPal.mp hv
  exact memPal.mpr ⟨h₁.trans h, h₂⟩

private theorem newPrefix {a : α} (h : u ∈ palFactors (a :: w) \ palFactors w) :
    u <+: a :: w ∧ u ≠ [] ∧ u.reverse = u ∧ ¬ u <:+: w := by
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hf, he, hp⟩ := memPal.mp hu
  have hnot : ¬ u <:+: w := fun hw => hn (memPal.mpr ⟨hw, he, hp⟩)
  exact ⟨(List.infix_cons_iff.mp hf).resolve_right hnot, he, hp, hnot⟩

private theorem newBound (a : α) (w : List α) : (palFactors (a :: w) \ palFactors w).card ≤ 1 := by
  have unique : ∀ u ∈ palFactors (a :: w) \ palFactors w,
      ∀ v ∈ palFactors (a :: w) \ palFactors w, u <+: v → u = v := by
    intro u hu v hv huv
    obtain ⟨_, _, hp, hn⟩ := newPrefix hu
    obtain ⟨hv', _, hq, _⟩ := newPrefix hv
    have hs' : u <:+ v := by simpa only [hp, hq] using List.reverse_suffix.mpr huv
    obtain ⟨t, ht⟩ := hv'
    obtain ⟨s, hs⟩ := hs'
    cases s with
    | nil => exact hs
    | cons b s =>
      rw [← hs, List.cons_append, List.cons_append] at ht
      exact (hn ⟨s, t, (List.cons.inj ht).2⟩).elim
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rcases List.prefix_or_prefix_of_prefix (newPrefix hu).1 (newPrefix hv).1 with h | h
  · exact unique u hu v hv h
  · exact (unique v hv u hu h).symm

private theorem palBound (w : List α) : (palFactors w).card ≤ w.length := by
  induction w with
  | nil => simp [palFactors, factors]
  | cons a w ih =>
    have sub := palMono (List.suffix_cons a w).isInfix
    have diff := newBound a w
    rw [List.length_cons, ← Finset.card_sdiff_add_card_eq_card sub]
    omega

end

private def boundedRun (w : List ℕ) (a r : ℕ) : Prop :=
  ∀ n, List.replicate n a <:+: w → n ≤ r

private theorem combine {x y : List ℕ} {a s t : ℕ} (hx : IsRich x) (hy : IsRich y)
    (xl : ∀ b ∈ x, b ≤ a) (yr : ∀ b ∈ y, a ≤ b)
    (xs : List.replicate s a <:+ x) (yt : List.replicate t a <+: y)
    (xb : boundedRun x a s) (yb : boundedRun y a t) : IsRich (x ++ y) := by
  let shift (p : List ℕ) := List.replicate (max s t + p.length) a
  have common (p : List ℕ) (h : p ∈ palFactors x ∩ palFactors y) :
      p = List.replicate p.length a := by
    obtain ⟨hx',hy'⟩ := Finset.mem_inter.mp h
    apply List.eq_replicate_length.mpr
    intro b hb
    exact le_antisymm (xl b ((memPal.mp hx').1.subset hb)) (yr b ((memPal.mp hy').1.subset hb))
  have extend (p : List ℕ) (hp : p ∈ palFactors x ∩ palFactors y) :
      shift p ∈ palFactors (x ++ y) \ (palFactors x ∪ palFactors y) := by
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
    obtain ⟨hi,hn,_⟩ := memPal.mp hp₁
    have hpos := List.length_pos_iff.mpr hn
    have hs := xb p.length (by rw [← common p hp]; exact hi)
    have ht := yb p.length (by rw [← common p hp]; exact (memPal.mp hp₂).1)
    have seam : List.replicate (s + t) a <:+: x ++ y := by
      rw [← List.replicate_append_replicate]
      exact List.infix_append_iff.mpr (.inr (.inr ⟨_, _, rfl, xs, yt⟩))
    have inside : shift p <:+: List.replicate (s + t) a := by
      rw [List.infix_replicate_iff]
      simp only [shift, List.length_replicate, and_true]; omega
    apply Finset.mem_sdiff.mpr
    refine ⟨memPal.mpr ⟨inside.trans seam, by simp [shift]; omega, List.reverse_replicate⟩, ?_⟩
    intro he
    rcases Finset.mem_union.mp he with ha | ha
    · have := xb _ (memPal.mp ha).1; omega
    · have := yb _ (memPal.mp ha).1; omega
  have inj : Set.InjOn shift ↑(palFactors x ∩ palFactors y) := by
    intro p hp q hq he
    have hl := congrArg List.length he
    simp only [shift, List.length_replicate, Nat.add_left_cancel_iff] at hl
    exact (common p hp).trans (by rw [hl]; exact (common q hq).symm)
  have sub : palFactors x ∪ palFactors y ⊆ palFactors (x ++ y) :=
    Finset.union_subset (palMono List.infix_append_left) (palMono List.infix_append_right)
  have hcard := Finset.card_le_card_of_injOn shift extend inj
  apply le_antisymm (palBound _)
  rw [List.length_append, ← show (palFactors x).card = _ from hx, ← show (palFactors y).card = _ from hy,
    ← Finset.card_union_add_card_inter, ← Finset.card_sdiff_add_card_eq_card sub]
  omega

private def renameBit (a : ℕ) (b : Fin 2) := a + b.val

private theorem mapRich (a : ℕ) {w : List (Fin 2)} (hw : IsRich w) :
    IsRich (w.map (renameBit a)) := by
  have hinj : Function.Injective (renameBit a) := fun b c h => Fin.ext (Nat.add_left_cancel h)
  apply le_antisymm (palBound _)
  rw [List.length_map, ← show (palFactors w).card = _ from hw]
  apply Finset.card_le_card_of_injOn (List.map (renameBit a))
  · intro p hp
    obtain ⟨hi,hn,hr⟩ := memPal.mp hp
    exact memPal.mpr ⟨hi.map _, by simpa using hn, by rw [← List.map_reverse, hr]⟩
  · exact (List.map_injective_iff.mpr hinj).injOn

private theorem mapRun (a : ℕ) {b : Fin 2} {w : List (Fin 2)} {r : ℕ}
    (h : ¬ List.replicate (r + 1) b <:+: w) : boundedRun (w.map (renameBit a)) (renameBit a b) r := by
  intro n hn
  rw [← List.map_replicate, List.infix_map_iff] at hn
  obtain ⟨l, hl, he⟩ := hn
  have hinj : Function.Injective (renameBit a) := fun u v h => Fin.ext (Nat.add_left_cancel h)
  have eq := (List.map_injective_iff.mpr hinj) he
  subst l
  by_contra! hlt
  exact h ((List.infix_replicate_iff.mpr (by simp; omega)).trans hl)

private theorem keepRun {x y : List ℕ} {a r : ℕ} (hx : boundedRun x a r) (hy : a ∉ y) :
    boundedRun (x ++ y) a r := by
  intro n hn
  rcases List.infix_append_iff_ne_nil.mp hn with h | h | ⟨s,t,_,ht,he,_,hp⟩
  · exact hx _ h
  · by_contra! hlt
    exact hy (h.subset (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil t ht
    have heq : b = a := List.eq_of_mem_replicate (by rw [he]; exact List.mem_append_right _ hb)
    exact (hy (heq ▸ hp.subset hb)).elim

private def blocks {n : ℕ} (a : ℕ) (x : Fin n → List (Fin 2)) :=
  (List.finRange n).flatMap (fun i => (x i).map (renameBit (a + i.val)))

private theorem blocksRich {n : ℕ} (a : ℕ) (x : Fin n → List (Fin 2)) (hx : ∀ i, Admissible (x i)) :
    IsRich (blocks a x) ∧ (∀ b ∈ blocks a x, a ≤ b) ∧
    ∃ r, List.replicate r a <+: blocks a x ∧ boundedRun (blocks a x) a r := by
  induction n generalizing a with
  | zero =>
    refine ⟨by simp [blocks, IsRich, palFactors, factors], by simp [blocks], 0, List.nil_prefix, ?_⟩
    intro m hm
    simpa [blocks] using hm.length_le
  | succ n ih =>
    let u := (x 0).map (renameBit a)
    let y := fun i : Fin n => x i.succ
    let v := blocks (a + 1) y
    have split : blocks a x = u ++ v := by
      simp only [blocks, List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_zero,
        Nat.add_zero, u, v, y, Fin.val_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [split]
    obtain ⟨hy, lo, t, ht, bt⟩ := ih (a + 1) y (fun i => hx i.succ)
    obtain ⟨hr, ⟨r,z,_,hz,bz⟩, ⟨s,w,_,hw,bw⟩⟩ := hx 0
    have bounds : ∀ b ∈ u, a ≤ b ∧ b ≤ a + 1 := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      unfold renameBit; omega
    have ps : List.replicate s (a + 1) <:+ u := by
      unfold u
      rw [hw, List.map_append, List.map_cons, List.map_replicate]
      exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
    have pr : List.replicate r a <+: u := by
      unfold u
      rw [hz, List.map_append, List.map_replicate]
      exact List.prefix_append _ _
    refine ⟨combine (mapRich a hr) hy (fun b hb => (bounds b hb).2) lo ps ht (mapRun a bw) bt, ?_,
      r, pr.trans (List.prefix_append _ _), keepRun (mapRun a bz) ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact (bounds b h).1
      · exact Nat.le_trans (Nat.le_succ a) (lo b h)
    · exact fun h => Nat.not_succ_le_self a (lo a h)


private theorem recoverRich {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (w : List α) (hw : IsRich (w.map f)) : IsRich w := by
  have incl : palFactors (w.map f) ⊆ (palFactors w).image (List.map f) := by
    intro p hp
    obtain ⟨hi,hn,hr⟩ := memPal.mp hp
    obtain ⟨q,hq,rfl⟩ := List.infix_map_iff.mp hi
    rw [← List.map_reverse] at hr
    exact Finset.mem_image.mpr ⟨q,memPal.mpr ⟨hq, by simpa using hn,
      List.map_injective_iff.mpr hf hr⟩, rfl⟩
  unfold IsRich at hw
  rw [List.length_map] at hw
  exact le_antisymm (palBound _) (hw ▸ (Finset.card_le_card incl).trans Finset.card_image_le)

private theorem cut {α β : Type} (f g : α → List β) (hl : ∀ i, (f i).length = (g i).length)
    (l : List α) (he : l.flatMap f = l.flatMap g) (i : α) (hi : i ∈ l) : f i = g i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.flatMap_cons] at he
    obtain ⟨ha,ht⟩ := List.append_inj he (hl a)
    rcases List.mem_cons.mp hi with rfl | h
    · exact ha
    · exact ih ht h

private theorem ends {w : List (Fin 2)} (hw : Admissible w) :
    (∃ t, w = 0 :: t) ∧ (∃ t, w = t ++ [1]) := by
  obtain ⟨_,⟨r,u,hr,hu,_⟩,⟨s,v,hs,hv,_⟩⟩ := hw
  constructor
  · cases r with
    | zero => omega
    | succ n => rw [hu, List.replicate_succ, List.cons_append]; exact ⟨_, rfl⟩
  · cases s with
    | zero => omega
    | succ n =>
      rw [hv, show List.replicate (n + 1) (1 : Fin 2) = List.replicate n 1 ++ [1] by
        exact (List.replicate_append_replicate (m := 1)).symm]
      exact ⟨v ++ 0 :: List.replicate n 1, by simp⟩

section
variable {d : ℕ}

private def color (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) (b : Fin 2) :=
  σ ⟨i.val + b.val, by omega⟩

private def paint (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → List (Fin 2)) :=
  (List.finRange d).flatMap fun i => (x i).map (color σ i)

private theorem cover (hd : 0 < d) (j : Fin (d + 1)) :
    (∃ i : Fin d, j = i.castSucc) ∨ (∃ i : Fin d, j = i.succ) := by
  by_cases h : j.val < d
  · exact .inl ⟨⟨j.val,h⟩, rfl⟩
  · exact .inr ⟨⟨j.val-1, by omega⟩, Fin.ext (by simp; omega)⟩

private theorem painted (hd : 0 < d) (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → List (Fin 2))
    (hx : ∀ i, Admissible (x i)) : IsRich (paint σ x) ∧ ∀ j, j ∈ paint σ x := by
  constructor
  · let f := fun j => (σ.symm j).val
    apply recoverRich f (Fin.val_injective.comp σ.symm.injective)
    have h : (paint σ x).map f = blocks 0 x := by
      simp only [paint, List.map_flatMap, List.map_map, blocks, Nat.zero_add]
      congr 1
      funext i
      apply congrArg (fun g => (x i).map g)
      funext b
      simp [f, color, renameBit]
    rw [h]
    exact (blocksRich 0 x hx).1
  · intro j
    obtain ⟨c,rfl⟩ := σ.surjective j
    rcases cover hd c with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨t, ht⟩ := (ends (hx i)).1
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨0, by rw [ht]; simp, rfl⟩⟩
    · obtain ⟨t, ht⟩ := (ends (hx i)).2
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨1, by rw [ht]; simp, rfl⟩⟩

private theorem paintInj (hd : 0 < d) (σ τ : Equiv.Perm (Fin (d + 1)))
    (x y : Fin d → List (Fin 2)) (hx : ∀ i, Admissible (x i)) (hy : ∀ i, Admissible (y i))
    (len : ∀ i, (x i).length = (y i).length) (he : paint σ x = paint τ y) : σ = τ ∧ x = y := by
  have eq (i : Fin d) : (x i).map (color σ i) = (y i).map (color τ i) :=
    cut (fun i => (x i).map (color σ i)) (fun i => (y i).map (color τ i))
      (by intro j; simp [len]) (List.finRange d) he i (List.mem_finRange i)
  have same : σ = τ := by
    ext j : 1
    rcases cover hd j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨s,hs⟩ := (ends (hx i)).1
      obtain ⟨t,ht⟩ := (ends (hy i)).1
      have h := eq i
      rw [hs, ht, List.map_cons, List.map_cons] at h
      exact (List.cons.inj h).1
    · obtain ⟨s,hs⟩ := (ends (hx i)).2
      obtain ⟨t,ht⟩ := (ends (hy i)).2
      have h := congrArg List.reverse (eq i)
      simp only [hs, ht, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h
      exact (List.cons.inj h).1
  subst τ
  refine ⟨rfl, ?_⟩
  funext i
  apply List.map_injective_iff.mpr _ (eq i)
  intro b c h
  have := congrArg Fin.val (σ.injective h)
  exact Fin.ext (Nat.add_left_cancel this)

private theorem package {n : ℕ} (w : List (Fin (d+1))) (h : w.length = n) (hr : IsRich w)
    (hc : ∀ j, j ∈ w) :
    ∃ f : {f : Fin n → Fin (d+1) // IsRich (List.ofFn f) ∧ Function.Surjective f}, List.ofFn f.val = w := by
  subst n
  refine ⟨⟨w.get, by rw [List.ofFn_get]; exact hr, ?_⟩, List.ofFn_get w⟩
  intro j
  exact List.mem_ofFn.mp (by rw [List.ofFn_get]; exact hc j)

private theorem boundAux (hd : 0 < d) (n : ℕ) (m : Fin d → ℕ) (hsum : ∑ i, m i = n) :
    (d + 1).factorial * ∏ i, A (m i) ≤ Rall (d + 1) n := by
  classical
  let X := Equiv.Perm (Fin (d + 1)) × ((i : Fin d) → {f : Fin (m i) → Fin 2 // Admissible (List.ofFn f)})
  let Y := {f : Fin n → Fin (d + 1) // IsRich (List.ofFn f) ∧ Function.Surjective f}
  let words (v : X) (i : Fin d) := List.ofFn (v.2 i).val
  have adm (v : X) (i : Fin d) : Admissible (words v i) := (v.2 i).property
  have existsF (v : X) : ∃ f : Y, List.ofFn f.val = paint v.1 (words v) := by
    obtain ⟨hr,hc⟩ := painted hd v.1 _ (adm v)
    refine package _ ?_ hr hc
    simp only [paint, words, List.length_flatMap, List.length_map, List.length_ofFn]
    rw [← List.ofFn_eq_map, List.sum_ofFn, hsum]
  choose F hF using existsF
  have inj : Function.Injective F := by
    intro v u h
    have he := (hF v).symm.trans ((congrArg (fun f : Y => List.ofFn f.val) h).trans (hF u))
    obtain ⟨hσ,hx⟩ := paintInj hd _ _ _ _ (adm v) (adm u) (by intro i; simp [words]) he
    refine Prod.ext hσ ?_
    funext i
    exact Subtype.ext (List.ofFn_injective (congrFun hx i))
  have h := Fintype.card_le_of_injective F inj
  simpa only [X, Y, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_subtype, A, Rall] using h

end

theorem solution (k n : ℕ) (m : Fin (k - 1) → ℕ) (hk : 2 ≤ k) (hn : 4 * (k - 1) ≤ n)
    (hsum : ∑ i, m i = n) (hbal : ∀ i j, m i ≤ m j + 1) :
    k.factorial * ∏ i, A (m i) ≤ Rall k n := by
  cases k with
  | zero => omega
  | succ d => exact boundAux (by omega) n m hsum
