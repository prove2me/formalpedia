-- Prove2me | solution 1 for Gabric2026.block_word_rich
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:17.567488+00:00
-- url     : https://prove2.me/submissions/04467e20-da9c-4020-abce-1a5c5bcff811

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

theorem solution (k : ℕ) (x : Fin (k - 1) → List (Fin 2)) (hx : ∀ i, Admissible (x i)) :
    IsRich ((List.finRange (k - 1)).flatMap (fun i => (x i).map (fun a => (i : ℕ) + (a : ℕ)))) := by
  have mapped (a : ℕ) (l : List (Fin 2)) :
      l.map (fun b => a + (b : ℕ)) = l.map (renameBit a) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      change (a + b.val) :: _ = (a + b.val) :: _
      exact congrArg (List.cons _) ih
  simp only [mapped]
  simpa only [blocks, zero_add] using (blocksRich 0 x hx).1
