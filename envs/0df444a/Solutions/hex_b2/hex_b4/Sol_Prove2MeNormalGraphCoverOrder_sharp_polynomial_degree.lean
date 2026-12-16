-- Prove2me | solution 1 for Prove2MeNormalGraphCoverOrder.sharp_polynomial_degree
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:39:31.044483+00:00
-- url     : https://prove2.me/submissions/5fd56c2f-8ba4-4d86-a19a-d40e33ba8450

import Definitions.hex_cb.hex_5d.Def_Prove2MeNormalGraphCoverOrder
import Mathlib

namespace NGCSol

open Finset Prove2MeNormalGraphCoverOrder

theorem growth_zero (s : ℕ) : growth 0 s = 0 := by simp [growth]

theorem growth_succ (c s : ℕ) : growth (c + 1) s = s + s * growth c s := by
  induction c with
  | zero => simp [growth]
  | succ m ih =>
    have h1 : growth (m + 2) s = growth (m + 1) s + s ^ (m + 2) := by
      unfold growth
      rw [show m + 2 = (m + 1) + 1 by ring, sum_Icc_succ_top (by omega)]
    have h2 : growth (m + 1) s = growth m s + s ^ (m + 1) := by
      unfold growth
      rw [sum_Icc_succ_top (by omega)]
    rw [h1, h2]
    rw [h2] at ih
    have e : s * s ^ (m + 1) = s ^ (m + 2) := by ring
    rw [mul_add, e]
    omega

section upper

variable {α : Type*} [DecidableEq α] (Adj : α → α → Prop) (s : ℕ)

theorem upper : ∀ c (W : Finset α) (C S : Finset (Finset α)),
    (∀ x ∈ W, (∃ A ∈ C, x ∈ A) ∧ ∃ B ∈ S, x ∈ B) →
    (∀ A ∈ C, A ⊆ W ∧ A.card ≤ c ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Adj x y) →
    (∀ B ∈ S, B ⊆ W ∧ B.card ≤ s ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ Adj x y) →
    (∀ A ∈ C, ∀ B ∈ S, ∃ x, x ∈ A ∧ x ∈ B) → W.card ≤ growth c s := by
  intro c
  induction c with
  | zero =>
    intro W C S hcov hC _ _
    rw [growth_zero]
    by_contra hne
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < W.card by omega)
    obtain ⟨A, hA, hxA⟩ := (hcov x hx).1
    have := (hC A hA).2.1
    rw [Nat.le_zero, card_eq_zero] at this
    rw [this] at hxA; simp at hxA
  | succ c ih =>
    intro W C S hcov hC hS hcross
    rcases W.eq_empty_or_nonempty with hW | ⟨x0, hx0⟩
    · rw [hW]; simp
    obtain ⟨S0, hS0, -⟩ := (hcov x0 hx0).2
    set X : α → Finset α := fun v => (C.filter (v ∈ ·)).biUnion (fun A => A.erase v) with hX
    have hsub : W ⊆ S0 ∪ S0.biUnion X := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := (hcov x hx).1
      obtain ⟨v, hvA, hvS⟩ := hcross A hA S0 hS0
      rw [mem_union]
      by_cases hxv : x = v
      · left; rw [hxv]; exact hvS
      · right
        rw [mem_biUnion]
        refine ⟨v, hvS, ?_⟩
        rw [hX, mem_biUnion]
        exact ⟨A, mem_filter.2 ⟨hA, hvA⟩, mem_erase.2 ⟨hxv, hxA⟩⟩
    have hXv : ∀ v, (X v).card ≤ growth c s := by
      intro v
      have hXW : ∀ y ∈ X v, ∃ A ∈ C, v ∈ A ∧ y ∈ A ∧ y ≠ v := by
        intro y hy
        rw [hX, mem_biUnion] at hy
        obtain ⟨A, hA, hyA⟩ := hy
        rw [mem_filter] at hA; rw [mem_erase] at hyA
        exact ⟨A, hA.1, hA.2, hyA.2, hyA.1⟩
      apply ih (X v) ((C.filter (v ∈ ·)).image (fun A => A.erase v))
        ((S.filter (fun B => v ∉ B)).image (fun B => B ∩ X v))
      · intro y hy
        obtain ⟨A, hA, hvA, hyA, hyv⟩ := hXW y hy
        constructor
        · exact ⟨A.erase v, mem_image.2 ⟨A, mem_filter.2 ⟨hA, hvA⟩, rfl⟩, mem_erase.2 ⟨hyv, hyA⟩⟩
        · have hyW : y ∈ W := (hC A hA).1 hyA
          obtain ⟨B, hB, hyB⟩ := (hcov y hyW).2
          have hvB : v ∉ B := by
            intro hvB
            exact (hS B hB).2.2 v hvB y hyB ((hC A hA).2.2 v hvA y hyA (Ne.symm hyv))
          exact ⟨B ∩ X v, mem_image.2 ⟨B, mem_filter.2 ⟨hB, hvB⟩, rfl⟩, mem_inter.2 ⟨hyB, hy⟩⟩
      · intro A' hA'
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
        rw [mem_filter] at hA
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rw [hX, mem_biUnion]
          exact ⟨A, mem_filter.2 hA, hy⟩
        · rw [card_erase_of_mem hA.2]; have := (hC A hA.1).2.1; omega
        · intro x hx y hy hxy
          exact (hC A hA.1).2.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
      · intro B' hB'
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
        rw [mem_filter] at hB
        refine ⟨inter_subset_right, ?_, ?_⟩
        · exact (card_le_card inter_subset_left).trans (hS B hB.1).2.1
        · intro x hx y hy
          exact (hS B hB.1).2.2 x (mem_of_mem_inter_left hx) y (mem_of_mem_inter_left hy)
      · intro A' hA' B' hB'
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
        rw [mem_filter] at hA hB
        obtain ⟨x, hxA, hxB⟩ := hcross A hA.1 B hB.1
        have hxv : x ≠ v := fun e => hB.2 (e ▸ hxB)
        refine ⟨x, mem_erase.2 ⟨hxv, hxA⟩, mem_inter.2 ⟨hxB, ?_⟩⟩
        rw [hX, mem_biUnion]
        exact ⟨A, mem_filter.2 hA, mem_erase.2 ⟨hxv, hxA⟩⟩
    calc W.card ≤ (S0 ∪ S0.biUnion X).card := card_le_card hsub
      _ ≤ S0.card + (S0.biUnion X).card := card_union_le _ _
      _ ≤ S0.card + ∑ v ∈ S0, (X v).card := by have := card_biUnion_le (s := S0) (t := X); omega
      _ ≤ S0.card + ∑ v ∈ S0, growth c s := by have := sum_le_sum (fun v (_ : v ∈ S0) => hXv v); omega
      _ = S0.card * (1 + growth c s) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ s * (1 + growth c s) := Nat.mul_le_mul_right _ (hS S0 hS0).2.1
      _ = growth (c + 1) s := by rw [growth_succ]; ring

end upper

theorem upper_main (c s : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (h : HasNormalCover c s G) :
    n ≤ growth c s := by
  obtain ⟨C, S, hcov, hC, hS, hcross⟩ := h
  have := upper G.Adj s c univ C S (fun x _ => hcov x)
    (fun A hA => ⟨subset_univ _, (hC A hA).1, (hC A hA).2⟩)
    (fun B hB => ⟨subset_univ _, (hS B hB).1, (hS B hB).2⟩) hcross
  simpa using this

theorem transfer {α : Type*} [DecidableEq α] (W : Finset α) (R : α → α → Prop)
    (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) (c s : ℕ) (C S : Finset (Finset α))
    (hcov : ∀ x ∈ W, (∃ A ∈ C, x ∈ A) ∧ ∃ B ∈ S, x ∈ B)
    (hC : ∀ A ∈ C, A ⊆ W ∧ A.card ≤ c ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y)
    (hS : ∀ B ∈ S, B ⊆ W ∧ B.card ≤ s ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcross : ∀ A ∈ C, ∀ B ∈ S, ∃ x, x ∈ A ∧ x ∈ B) :
    ∃ G : SimpleGraph (Fin W.card), HasNormalCover c s G := by
  classical
  set e := W.equivFin
  set f : Fin W.card → α := fun i => (e.symm i).1 with hfdef
  have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  have hfW : ∀ i, f i ∈ W := fun i => (e.symm i).2
  have hsurj : ∀ x ∈ W, ∃ i, f i = x := fun x hx => ⟨e ⟨x, hx⟩, by simp [hfdef]⟩
  let G : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => R (f i) (f j), symm := ⟨fun i j h => hsymm _ _ h⟩,
      loopless := ⟨fun i h => hirr _ h⟩ }
  set toF : Finset α → Finset (Fin W.card) := fun A => univ.filter (fun i => f i ∈ A) with htoF
  have hcard : ∀ A, (toF A).card ≤ A.card := fun A =>
    card_le_card_of_injOn f (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ h => hf h)
  refine ⟨G, C.image toF, S.image toF, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨A, hA, hiA⟩ := (hcov (f i) (hfW i)).1
    obtain ⟨B, hB, hiB⟩ := (hcov (f i) (hfW i)).2
    exact ⟨⟨toF A, mem_image_of_mem _ hA, by simp [htoF, hiA]⟩,
      ⟨toF B, mem_image_of_mem _ hB, by simp [htoF, hiB]⟩⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    refine ⟨(hcard A).trans (hC A hA).2.1, fun i hi j hj hij => ?_⟩
    simp only [htoF, mem_filter, mem_univ, true_and] at hi hj
    exact (hC A hA).2.2 _ hi _ hj (fun h => hij (hf h))
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    refine ⟨(hcard B).trans (hS B hB).2.1, fun i hi j hj => ?_⟩
    simp only [htoF, mem_filter, mem_univ, true_and] at hi hj
    exact (hS B hB).2.2 _ hi _ hj
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    obtain ⟨x, hxA, hxB⟩ := hcross A hA B hB
    obtain ⟨i, rfl⟩ := hsurj x ((hC A hA).1 hxA)
    exact ⟨i, by simp [htoF, hxA], by simp [htoF, hxB]⟩

section tree

variable {b : ℕ}

def W (b c : ℕ) : Finset (List (Fin b)) :=
  (Icc 1 c).biUnion (fun k => (univ : Finset (Fin k → Fin b)).image List.ofFn)

theorem mem_W {c : ℕ} (l : List (Fin b)) : l ∈ W b c ↔ 1 ≤ l.length ∧ l.length ≤ c := by
  unfold W
  rw [mem_biUnion]
  constructor
  · rintro ⟨k, hk, hl⟩
    obtain ⟨g, -, rfl⟩ := mem_image.1 hl
    rw [mem_Icc] at hk; simpa using hk
  · rintro ⟨h1, h2⟩
    refine ⟨l.length, mem_Icc.2 ⟨h1, h2⟩, mem_image.2 ⟨fun i => l[i], mem_univ _, ?_⟩⟩
    exact List.ofFn_getElem

theorem card_W (c : ℕ) : (W b c).card = growth c b := by
  unfold W growth
  rw [card_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨g, -, rfl⟩ := mem_image.1 h1
    obtain ⟨g', -, hg'⟩ := mem_image.1 h2
    have := congrArg List.length hg'
    simp at this
    exact hkk' this.symm

def Rel (u v : List (Fin b)) : Prop := u ≠ v ∧ (u <+: v ∨ v <+: u)

theorem take_prefix_take (L : List (Fin b)) {k k' : ℕ} (h : k ≤ k') : L.take k <+: L.take k' := by
  have : L.take k = (L.take k').take k := by rw [List.take_take, min_eq_left h]
  rw [this]; exact List.take_prefix _ _

def stab (d : Fin b) (c : ℕ) (p : List (Fin b)) : Finset (List (Fin b)) :=
  (((range (c - 1)) ×ˢ (univ : Finset (Fin b))).filter (fun kx => kx.2 ≠ p.getD kx.1 d)).image
      (fun kx => p.take kx.1 ++ [kx.2]) ∪
    (univ : Finset (Fin b)).image (fun x => p ++ [x])

theorem mem_stab {d : Fin b} {c : ℕ} {p : List (Fin b)} (hp : p.length = c - 1) (u : List (Fin b)) :
    u ∈ stab d c p ↔ ∃ k x, k ≤ c - 1 ∧ u = p.take k ++ [x] ∧ (k < c - 1 → x ≠ p.getD k d) := by
  unfold stab
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨⟨k, x⟩, hkx, rfl⟩ | ⟨x, -, rfl⟩)
    · rw [mem_filter, mem_product, mem_range] at hkx
      exact ⟨k, x, by omega, rfl, fun _ => hkx.2⟩
    · refine ⟨c - 1, x, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
      rw [List.take_of_length_le (by omega)]
  · rintro ⟨k, x, hk, rfl, hx⟩
    rcases Nat.lt_or_ge k (c - 1) with h | h
    · left
      exact ⟨(k, x), by rw [mem_filter, mem_product, mem_range]; exact ⟨⟨h, mem_univ _⟩, hx h⟩, rfl⟩
    · right
      refine ⟨x, mem_univ _, ?_⟩
      rw [List.take_of_length_le (by omega)]

theorem stab_prefix {d : Fin b} {c : ℕ} {p : List (Fin b)} (hp : p.length = c - 1)
    {u v : List (Fin b)} (hu : u ∈ stab d c p) (hv : v ∈ stab d c p) (huv : u <+: v) : u = v := by
  rw [mem_stab hp] at hu hv
  obtain ⟨k, x, hk, rfl, hx⟩ := hu
  obtain ⟨k', x', hk', rfl, hx'⟩ := hv
  have hlen := huv.length_le
  simp only [List.length_append, List.length_take, List.length_singleton] at hlen
  rw [min_eq_left (by omega), min_eq_left (by omega)] at hlen
  rcases Nat.lt_or_ge k k' with hlt | hge
  · exfalso
    have e1 := List.prefix_iff_eq_take.1 huv
    simp only [List.length_append, List.length_take, List.length_singleton,
      min_eq_left (show k ≤ p.length by omega)] at e1
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left (by omega)] at e1
    have hkp : k < p.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hkp] at e1
    simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true] at e1
    apply hx (by omega)
    rw [e1, List.getD_eq_getElem]
  · have hkk : k = k' := by omega
    subst hkk
    exact huv.eq_of_length (by simp)

end tree

theorem lower (c s : ℕ) (hc : 0 < c) (hcs : c + 1 ≤ s) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasNormalCover c s G ∧
      growth c ((s - 1) / c + 1) ≤ n := by
  classical
  set b := (s - 1) / c + 1 with hb
  have hdiv : 1 ≤ (s - 1) / c := (Nat.le_div_iff_mul_le hc).2 (by omega)
  have hb2 : 2 ≤ b := by omega
  have hsize : c * (b - 1) + 1 ≤ s := by
    have := Nat.div_mul_le_self (s - 1) c
    have e : b - 1 = (s - 1) / c := by omega
    rw [e, mul_comm]; omega
  set d : Fin b := ⟨0, by omega⟩ with hd
  set d1 : Fin b := ⟨1, by omega⟩ with hd1
  set Leaves := (W b c).filter (fun L => L.length = c) with hLeaves
  set Ps := (univ : Finset (Fin (c - 1) → Fin b)).image List.ofFn with hPs
  have mem_Ps : ∀ p, p ∈ Ps ↔ p.length = c - 1 := by
    intro p
    rw [hPs, mem_image]
    constructor
    · rintro ⟨g, -, rfl⟩; simp
    · intro hp
      refine ⟨fun i => p[i.val]'(by omega), mem_univ _, ?_⟩
      apply List.ext_getElem (by simp [hp])
      intro j h1 h2; simp
  set K : List (Fin b) → Finset (List (Fin b)) := fun L => (Icc 1 c).image (fun k => L.take k) with hK
  set C := Leaves.image K with hC
  set S := Ps.image (stab d c) with hS
  have hfc : ∀ p : List (Fin b), (((range (c - 1)) ×ˢ (univ : Finset (Fin b))).filter
      (fun kx => kx.2 ≠ p.getD kx.1 d)).card = (c - 1) * (b - 1) := by
    intro p
    rw [card_filter, sum_product]
    have : ∀ k, ∑ x : Fin b, (if x ≠ p.getD k d then 1 else 0) = b - 1 := by
      intro k
      rw [sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rfl
    simp only [this, sum_const, card_range, smul_eq_mul]
  suffices key : ∃ G : SimpleGraph (Fin (W b c).card), HasNormalCover c s G by
    obtain ⟨G, hG⟩ := key
    exact ⟨(W b c).card, G, hG, by rw [card_W]⟩
  refine transfer (W b c) Rel (fun x y h => ⟨Ne.symm h.1, h.2.symm⟩)
    (fun x h => h.1 rfl) c s C S ?_ ?_ ?_ ?_
  · -- covering
    intro l hl
    rw [mem_W] at hl
    constructor
    · set L := l ++ List.replicate (c - l.length) d with hL
      have hLlen : L.length = c := by simp [hL]; omega
      refine ⟨K L, mem_image.2 ⟨L, mem_filter.2 ⟨(mem_W L).2 ⟨by omega, by omega⟩, hLlen⟩, rfl⟩, ?_⟩
      refine mem_image.2 ⟨l.length, mem_Icc.2 ⟨hl.1, hl.2⟩, ?_⟩
      simp [hL]
    · have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl
      set m := l.length with hm
      set q := l.take (m - 1) with hq
      set x := l.getLast hne with hx
      have hlq : l = q ++ [x] := by
        rw [hq, hx, ← List.dropLast_eq_take, List.dropLast_append_getLast]
      have hqlen : q.length = m - 1 := by simp [hq]; omega
      rcases Nat.lt_or_ge m c with hmc | hmc
      · set y : Fin b := if x = d then d1 else d with hy
        have hxy : x ≠ y := by
          rw [hy]; split_ifs with h
          · rw [h, hd, hd1]; simp
          · exact h
        set p := q ++ y :: List.replicate (c - 1 - m) d with hp
        have hplen : p.length = c - 1 := by simp [hp, hqlen]; omega
        refine ⟨stab d c p, mem_image.2 ⟨p, (mem_Ps p).2 hplen, rfl⟩, ?_⟩
        rw [mem_stab hplen]
        refine ⟨m - 1, x, by omega, ?_, fun _ => ?_⟩
        · rw [hp, ← hqlen, List.take_left' rfl]; exact hlq
        · rw [hp, List.getD_eq_getElem _ _ (by simp [hqlen])]
          rw [List.getElem_append_right (by omega)]
          simp [hqlen]
          exact hxy
      · have hqc : q.length = c - 1 := by omega
        refine ⟨stab d c q, mem_image.2 ⟨q, (mem_Ps q).2 hqc, rfl⟩, ?_⟩
        rw [mem_stab hqc]
        refine ⟨c - 1, x, le_rfl, ?_, fun h => absurd h (lt_irrefl _)⟩
        rw [List.take_of_length_le (by omega)]; exact hlq
  · -- cliques
    intro A hA
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hA
    rw [hLeaves, mem_filter] at hL
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
      rw [mem_Icc] at hk
      rw [mem_W]; simp only [List.length_take, hL.2]; omega
    · exact card_image_le.trans (by simp)
    · intro u hu v hv huv
      obtain ⟨k, -, rfl⟩ := mem_image.1 hu
      obtain ⟨k', -, rfl⟩ := mem_image.1 hv
      refine ⟨huv, ?_⟩
      rcases le_total k k' with h | h
      · exact Or.inl (take_prefix_take L h)
      · exact Or.inr (take_prefix_take L h)
  · -- stable sets
    intro B hB
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hB
    rw [mem_Ps] at hp
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [mem_stab hp] at hu
      obtain ⟨k, x, hk, rfl, -⟩ := hu
      rw [mem_W]; simp only [List.length_append, List.length_take, List.length_singleton]
      rw [min_eq_left (by omega)]; omega
    · unfold stab
      calc _ ≤ _ := card_union_le _ _
        _ ≤ (c - 1) * (b - 1) + b := by
            have h1 := card_image_le (s := ((range (c - 1)) ×ˢ (univ : Finset (Fin b))).filter
              (fun kx => kx.2 ≠ p.getD kx.1 d)) (f := fun kx => p.take kx.1 ++ [kx.2])
            have h2 := card_image_le (s := (univ : Finset (Fin b))) (f := fun x => p ++ [x])
            rw [hfc p] at h1
            rw [card_univ, Fintype.card_fin] at h2
            omega
        _ ≤ s := by
            have : (c - 1) * (b - 1) + b = c * (b - 1) + 1 := by
              obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
              obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
              rw [hb']; simp; ring
            omega
    · intro u hu v hv hR
      rcases hR.2 with h | h
      · exact hR.1 (stab_prefix hp hu hv h)
      · exact hR.1 (stab_prefix hp hv hu h).symm
  · -- cross intersection
    intro A hA B hB
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hA
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hB
    rw [hLeaves, mem_filter] at hL
    rw [mem_Ps] at hp
    have hLlen := hL.2
    have hex : ∃ k, k = c - 1 ∨ (k < c - 1 ∧ L.getD k d ≠ p.getD k d) := ⟨c - 1, Or.inl rfl⟩
    set k := Nat.find hex with hkdef
    have hk := Nat.find_spec hex
    have hkle : k ≤ c - 1 := Nat.find_min' hex (Or.inl rfl)
    have hagree : ∀ j < k, L.getD j d = p.getD j d := by
      intro j hj
      have := Nat.find_min hex hj
      push Not at this
      exact this.2 (by omega)
    have htake : L.take k = p.take k := by
      apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      simp only [List.getElem_take]
      have := hagree j (by simp at h1; omega)
      rwa [List.getD_eq_getElem _ _ (by simp at h1; omega),
        List.getD_eq_getElem _ _ (by simp at h2; omega)] at this
    have hLk : L.take (k + 1) = p.take k ++ [L.getD k d] := by
      rw [List.take_succ, List.getElem?_eq_getElem (by omega), htake,
        List.getD_eq_getElem _ _ (by omega)]
      rfl
    refine ⟨L.take (k + 1), mem_image.2 ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    rw [mem_stab hp, hLk]
    refine ⟨k, L.getD k d, hkle, rfl, fun hlt => ?_⟩
    rcases hk with h | h
    · omega
    · exact h.2

end NGCSol

theorem solution (c s : ℕ) (hc : 0 < c) (_hs : 0 < s) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), Prove2MeNormalGraphCoverOrder.HasNormalCover c s G →
      n ≤ Prove2MeNormalGraphCoverOrder.growth c s) ∧
    (c + 1 ≤ s → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Prove2MeNormalGraphCoverOrder.HasNormalCover c s G ∧
      Prove2MeNormalGraphCoverOrder.growth c ((s - 1) / c + 1) ≤ n) :=
  ⟨fun n G h => NGCSol.upper_main c s n G h, fun h => NGCSol.lower c s hc h⟩
