-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.square_witness_or_partition
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:45:01.793568+00:00
-- url     : https://prove2.me/submissions/9bb49e89-615a-4a6c-b1ce-5a0d904ed33b

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators

/-- Oriented slot edges observed at adjacent cells. -/
private def observedEdge {m L : ℕ} (g : Cell L → Fin m) (z w : Slot m) : Prop :=
  (∃ p q : Cell L, (q.1.val = p.1.val + 1 ∧ q.2 = p.2) ∧
    z = (g p, 1) ∧ w = (g q, 3)) ∨
  (∃ p q : Cell L, (q.2.val = p.2.val + 1 ∧ q.1 = p.1) ∧
    z = (g p, 0) ∧ w = (g q, 2))

/-- A nontrivial equivalence class contains at least one original edge. -/
private theorem edgeInClass {α : Type*} {E : α → α → Prop} {x y : α}
    (h : Relation.EqvGen E x y) :
    x = y ∨ ∃ a b, E a b ∧ Relation.EqvGen E x a ∧ Relation.EqvGen E x b := by
  induction h with
  | rel x y h =>
    exact Or.inr ⟨x, y, h, .refl x, .rel x y h⟩
  | refl x => exact Or.inl rfl
  | symm x y h ih =>
    rcases ih with e | ⟨a, b, he, ha, hb⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨a, b, he, .trans _ _ _ (.symm _ _ h) ha,
        .trans _ _ _ (.symm _ _ h) hb⟩
  | trans x y z hxy _ ihxy ihyz =>
    rcases ihxy with e | p
    · subst y
      exact ihyz
    · exact Or.inr p

/-- The equivalence closure of the observed edges gives a partition into monochromatic
components, whose two-element components consist of an opposite-direction edge. -/
theorem observedComponents {c n m L : ℕ} (T : Tuple c n) (φ : Fin m ↪ Fin n)
    (g : Cell L → Fin m) (hmatch : squareMatches T φ g) :
    ∃ Q : Blocks m, part Q ∧ monoOn T φ Q ∧
      (∀ B ∈ Q, B.card = 2 →
        (∃ s t : Fin m, B = {(s, 1), (t, 3)}) ∨
        (∃ s t : Fin m, B = {(s, 0), (t, 2)})) ∧
      (∀ p q : Cell L, (q.1.val = p.1.val + 1 ∧ q.2 = p.2) →
        ∃ B ∈ Q, (g p, 1) ∈ B ∧ (g q, 3) ∈ B) ∧
      (∀ p q : Cell L, (q.2.val = p.2.val + 1 ∧ q.1 = p.1) →
        ∃ B ∈ Q, (g p, 0) ∈ B ∧ (g q, 2) ∈ B) := by
  classical
  let C : Slot m → Finset (Slot m) :=
    fun z => Finset.univ.filter (fun w => Relation.EqvGen (observedEdge g) z w)
  let Q : Blocks m := Finset.univ.image C
  have hc (z w : Slot m) : w ∈ C z ↔ Relation.EqvGen (observedEdge g) z w := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hq (z : Slot m) : C z ∈ Q := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  have hself (z : Slot m) : z ∈ C z := (hc z z).mpr (.refl z)
  have heq (z w : Slot m) (h : w ∈ C z) : C z = C w := by
    ext v
    rw [hc, hc]
    exact ⟨fun hv => .trans _ _ _ (.symm _ _ ((hc z w).mp h)) hv,
      fun hv => .trans _ _ _ ((hc z w).mp h) hv⟩
  have hcol (z w : Slot m) (h : Relation.EqvGen (observedEdge g) z w) :
      T (φ z.1) z.2 = T (φ w.1) w.2 := by
    induction h with
    | rel z w he =>
      rcases he with ⟨p, q, hpq, rfl, rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩
      · exact (hmatch p q).1 hpq
      · exact (hmatch p q).2 hpq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hedge (z w : Slot m) (h : observedEdge g z w) :
      ∃ B ∈ Q, z ∈ B ∧ w ∈ B :=
    ⟨C z, hq z, hself z, (hc z w).mpr (.rel z w h)⟩
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨z, hself z⟩
  · intro z
    refine ⟨C z, ⟨hq z, hself z⟩, ?_⟩
    intro B hB
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB.1
    exact heq w z hB.2
  · intro B hB z w hz hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
    exact (hcol v z ((hc v z).mp hz)).symm.trans (hcol v w ((hc v w).mp hw))
  · intro B hB hcard
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ C z := by rw [habs]; exact Finset.mem_insert_self _ _
    have hb : b ∈ C z := by rw [habs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hconn : Relation.EqvGen (observedEdge g) a b :=
      .trans _ _ _ (.symm _ _ ((hc z a).mp ha)) ((hc z b).mp hb)
    rcases edgeInClass hconn with h | ⟨x, y, hxy, hx, hy⟩
    · exact (hab h).elim
    have hx' : x ∈ C z := (hc z x).mpr (.trans _ _ _ ((hc z a).mp ha) hx)
    have hy' : y ∈ C z := (hc z y).mpr (.trans _ _ _ ((hc z a).mp ha) hy)
    have hne : x ≠ y := by
      rcases hxy with ⟨p, q, _, rfl, rfl⟩ | ⟨p, q, _, rfl, rfl⟩
      · intro h
        exact (by decide : (1 : Fin 4) ≠ 3) (congrArg Prod.snd h)
      · intro h
        exact (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)
    have hpair : ({x, y} : Finset (Slot m)) = C z := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx'
        · exact hy'
      · rw [hcard, Finset.card_pair hne]
    rcases hxy with ⟨p, q, _, rfl, rfl⟩ | ⟨p, q, _, rfl, rfl⟩
    · exact Or.inl ⟨g p, g q, hpair.symm⟩
    · exact Or.inr ⟨g p, g q, hpair.symm⟩
  · intro p q h
    exact hedge _ _ (Or.inl ⟨p, q, h, rfl, rfl⟩)
  · intro p q h
    exact hedge _ _ (Or.inr ⟨p, q, h, rfl, rfl⟩)

/-- The sum of block sizes of a partition of the slots. -/
theorem square_part_size_sum {m : ℕ} {Q : Blocks m} (hp : part Q) :
    ∑ B ∈ Q, B.card = 4 * m := by
  have hu : Q.biUnion id = Finset.univ := by
    ext z
    constructor
    · exact fun _ => Finset.mem_univ z
    · intro _
      obtain ⟨B, hB, _⟩ := hp.2 z
      exact Finset.mem_biUnion.mpr ⟨B, hB.1, hB.2⟩
  have hd : (Q : Set (Finset (Slot m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    refine Finset.disjoint_left.mpr ?_
    intro z hzA hzB
    obtain ⟨C, _, huC⟩ := hp.2 z
    exact hne ((huC A ⟨hA, hzA⟩).trans (huC B ⟨hB, hzB⟩).symm)
  calc
    ∑ B ∈ Q, B.card = (Q.biUnion id).card := (Finset.card_biUnion hd).symm
    _ = 4 * m := by rw [hu]; simp [Fintype.card_prod, Nat.mul_comm]

private theorem square_single_indicator {m : ℕ} (Q : Blocks m) :
    singles Q = ∑ B ∈ Q, (if B.card = 1 then 1 else 0) := by
  rw [← Finset.sum_filter]
  simp [singles]

/-- The doubled block count is related to total excess and singleton count. -/
theorem square_part_balance {m : ℕ} {Q : Blocks m} (hp : part Q) :
    4 * m + singles Q = 2 * Q.card + excess Q := by
  rw [← square_part_size_sum hp, square_single_indicator, excess, ← Finset.sum_add_distrib]
  have heq : 2 * Q.card = ∑ _B ∈ Q, (2 : ℕ) := by simp [Nat.mul_comm]
  rw [heq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  have hpos := Finset.card_pos.mpr (hp.1 B hB)
  split <;> omega

/-- The four block-size identities, with the number of nonsingletons explicit. -/
theorem square_part_identities {m : ℕ} {Q : Blocks m} (hp : part Q) :
    let h := (Q.filter (fun B => B.card ≠ 1)).card
    let k := 4 * m - Q.card
    4 * m = singles Q + 2 * h + excess Q ∧
      Q.card = singles Q + h ∧ k = h + excess Q ∧
      2 * k + singles Q = 4 * m + excess Q := by
  have hcount : Q.card = singles Q + (Q.filter (fun B => B.card ≠ 1)).card := by
    rw [square_single_indicator]
    have hc : (Q.filter (fun B => B.card ≠ 1)).card =
        ∑ B ∈ Q, (if B.card ≠ 1 then 1 else 0) := by
      rw [← Finset.sum_filter]
      simp
    rw [hc, ← Finset.sum_add_distrib]
    calc
      Q.card = ∑ _B ∈ Q, (1 : ℕ) := by simp
      _ = ∑ B ∈ Q, ((if B.card = 1 then 1 else 0) +
          (if B.card ≠ 1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro B _
        by_cases h : B.card = 1 <;> simp [h]
  have hbalance := square_part_balance hp
  dsimp only
  omega

/-- The size of the excess cannot exceed the total slot count. -/
theorem square_excess_le {m : ℕ} {Q : Blocks m} (hp : part Q) :
    excess Q ≤ 4 * m := by
  rw [← square_part_size_sum hp, excess]
  exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)

/-- The singleton count and excess have the same parity. -/
theorem square_part_parity {m : ℕ} {Q : Blocks m} (hp : part Q) :
    singles Q % 2 = excess Q % 2 := by
  have h := square_part_balance hp
  omega

/-- A partition without singleton blocks has even excess. -/
theorem square_excess_zero {m : ℕ} {Q : Blocks m} (hp : part Q)
    (hq : singles Q = 0) (he : excess Q < 2) : excess Q = 0 := by
  have h := square_part_parity hp
  omega

/-- The number of slots in exceptional blocks is bounded by the singleton count plus
three times the excess. -/
theorem square_exceptional_card_le {m : ℕ} {Q : Blocks m} (hp : part Q) :
    ((Q.filter (fun B => B.card ≠ 2)).biUnion id).card ≤ singles Q + 3 * excess Q := by
  calc
    _ ≤ ∑ B ∈ Q.filter (fun B => B.card ≠ 2), B.card := Finset.card_biUnion_le
    _ = ∑ B ∈ Q, (if B.card ≠ 2 then B.card else 0) := Finset.sum_filter _ _
    _ ≤ singles Q + 3 * excess Q := by
      rw [square_single_indicator, excess, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro B hB
      have hpos := Finset.card_pos.mpr (hp.1 B hB)
      split <;> split <;> omega

/-- A single axis of pair blocks defines an injective partial map, extendible to a permutation. -/
private theorem completeAxisPairs {m : ℕ} {Q : Blocks m} (hp : part Q)
    {i j : Fin 4} (hij : i ≠ j) :
    ∃ r : Perm m, ∀ s t : Fin m, ({(s, i), (t, j)} : Finset (Slot m)) ∈ Q → r s = t := by
  classical
  let R : Fin m → Fin m → Prop := fun s t => ({(s,i),(t,j)} : Finset (Slot m)) ∈ Q
  have right_unique : ∀ s t t', R s t → R s t' → t = t' := by
    intro s t t' h h'
    have he := (hp.2 (s,i)).unique (y₁ := {(s,i),(t,j)}) (y₂ := {(s,i),(t',j)})
      ⟨h, by simp⟩ ⟨h', by simp⟩
    have hm : (t,j) ∈ ({(s,i),(t',j)} : Finset (Slot m)) := by rw [← he]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Ne.symm hij] using hm
  have left_unique : ∀ s s' t, R s t → R s' t → s = s' := by
    intro s s' t h h'
    have he := (hp.2 (t,j)).unique (y₁ := {(s,i),(t,j)}) (y₂ := {(s',i),(t,j)})
      ⟨h, by simp⟩ ⟨h', by simp⟩
    have hm : (s,i) ∈ ({(s',i),(t,j)} : Finset (Slot m)) := by rw [← he]; simp
    simpa [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hij] using hm
  let f : {s // ∃ t, R s t} → {t // ∃ s, R s t} := fun s =>
    ⟨Classical.choose s.property, ⟨s.val, Classical.choose_spec s.property⟩⟩
  have hf : ∀ s, R s.val (f s).val := fun s => Classical.choose_spec s.property
  have hinj : Function.Injective f := by
    intro s s' he
    apply Subtype.ext
    exact left_unique _ _ _ (hf s) (by rw [he]; exact hf s')
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨s, hs⟩ := t.property
    refine ⟨⟨s, ⟨t.val, hs⟩⟩, Subtype.ext ?_⟩
    exact right_unique s _ _ (hf ⟨s, ⟨t.val, hs⟩⟩) hs
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e.extendSubtype, ?_⟩
  intro s t h
  have hs : ∃ t, R s t := ⟨t, h⟩
  rw [Equiv.extendSubtype_apply_of_mem e s hs]
  exact right_unique s _ _ (hf ⟨s, hs⟩) h

/-- Horizontal and vertical two-slot blocks extend to permutations of all labels. -/
theorem completeSquarePairs {m : ℕ} {Q : Blocks m} (hp : part Q)
    (hpairs : ∀ B ∈ Q, B.card = 2 →
      (∃ s t : Fin m, B = {(s, 1), (t, 3)}) ∨
      (∃ s t : Fin m, B = {(s, 0), (t, 2)})) :
    ∃ r u : Perm m, ∀ B ∈ Q, B.card = 2 →
      (∃ s, B = hBlock r s) ∨ (∃ s, B = vBlock u s) := by
  obtain ⟨r, hr⟩ := completeAxisPairs hp (i := 1) (j := 3) (by decide)
  obtain ⟨u, hu⟩ := completeAxisPairs hp (i := 0) (j := 2) (by decide)
  refine ⟨r, u, ?_⟩
  intro B hB hcard
  rcases hpairs B hB hcard with ⟨s,t,rfl⟩ | ⟨s,t,rfl⟩
  · exact Or.inl ⟨s, by simp only [hBlock, hr s t hB]⟩
  · exact Or.inr ⟨s, by simp only [vBlock, hu s t hB]⟩

private def eastStep {L : ℕ} (p q : Cell L) : Prop :=
  q.1.val = p.1.val + 1 ∧ q.2 = p.2

private def northStep {L : ℕ} (p q : Cell L) : Prop :=
  q.2.val = p.2.val + 1 ∧ q.1 = p.1

private def coversSteps {m L : ℕ} (Q : Blocks m) (g : Cell L → Fin m)
    (a b : Fin 4) (step : Cell L → Cell L → Prop) : Prop :=
  ∀ p q, step p q → ∃ B ∈ Q, (g p, a) ∈ B ∧ (g q, b) ∈ B

private noncomputable def boundaryLabels {m L : ℕ} (g : Cell L → Fin m) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun s => ¬ ∃ p, inside p ∧ g p = s)

private lemma mem_boundaryLabels {m L : ℕ} (g : Cell L → Fin m) (s : Fin m) :
    s ∈ boundaryLabels g ↔ ¬ ∃ p, inside p ∧ g p = s := by
  classical simp [boundaryLabels]

private lemma card_boundaryLabels {m L : ℕ} (g : Cell L → Fin m) :
    (boundaryLabels g).card = fringe g := by
  classical rw [fringe, Nat.card_eq_fintype_card, Fintype.card_subtype, boundaryLabels]

private lemma interior_slot_neighbor {m L : ℕ} {g : Cell L → Fin m} {Q : Blocks m}
    (hE : coversSteps Q g 1 3 eastStep) (hN : coversSteps Q g 0 2 northStep)
    {p : Cell L} (hi : inside p) (d : Fin 4) :
    ∃ B ∈ Q, (g p, d) ∈ B ∧ ∃ z ∈ B, z ≠ (g p, d) := by
  obtain ⟨hx, hx', hy, hy'⟩ := hi
  fin_cases d
  · let q : Cell L := (p.1, ⟨p.2.val + 1, hy'⟩)
    obtain ⟨B, hB, hz, hw⟩ := hN p q ⟨rfl, rfl⟩
    exact ⟨B, hB, hz, _, hw, fun h => (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd h)⟩
  · let q : Cell L := (⟨p.1.val + 1, hx'⟩, p.2)
    obtain ⟨B, hB, hz, hw⟩ := hE p q ⟨rfl, rfl⟩
    exact ⟨B, hB, hz, _, hw, fun h => (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.snd h)⟩
  · let q : Cell L := (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
    obtain ⟨B, hB, hz, hw⟩ := hN q p ⟨by change p.2.val = p.2.val - 1 + 1; omega, rfl⟩
    exact ⟨B, hB, hw, _, hz, fun h => (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd h)⟩
  · let q : Cell L := (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
    obtain ⟨B, hB, hz, hw⟩ := hE q p ⟨by change p.1.val = p.1.val - 1 + 1; omega, rfl⟩
    exact ⟨B, hB, hw, _, hz, fun h => (by decide : (1 : Fin 4) ≠ 3) (congrArg Prod.snd h)⟩

/-- A singleton slot belongs to a label with no interior occurrence. -/
private theorem singles_le_fringe {m L : ℕ} {g : Cell L → Fin m} {Q : Blocks m}
    (hp : part Q) (hE : coversSteps Q g 1 3 eastStep) (hN : coversSteps Q g 0 2 northStep) :
    singles Q ≤ 4 * fringe g := by
  classical
  let A := (boundaryLabels g) ×ˢ (Finset.univ : Finset (Fin 4))
  have hsub : Q.filter (fun B => B.card = 1) ⊆ A.image (fun z => {z}) := by
    intro B hB
    obtain ⟨hBQ, hcard⟩ := Finset.mem_filter.mp hB
    obtain ⟨⟨s,d⟩, rfl⟩ := Finset.card_eq_one.mp hcard
    refine Finset.mem_image.mpr ⟨(s,d), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    apply (mem_boundaryLabels g s).mpr
    rintro ⟨p, hi, rfl⟩
    obtain ⟨C, hC, hz, w, hw, hne⟩ := interior_slot_neighbor hE hN hi d
    have heq := (hp.2 (g p, d)).unique ⟨hC, hz⟩ ⟨hBQ, Finset.mem_singleton_self _⟩
    subst C
    exact hne (Finset.mem_singleton.mp hw)
  calc
    singles Q ≤ _ := Finset.card_le_card hsub
    _ ≤ A.card := Finset.card_image_le
    _ = _ := by simp [A, card_boundaryLabels, Nat.mul_comm]

private def exceptionalSlots {m : ℕ} (Q : Blocks m) : Finset (Slot m) :=
  (Q.filter (fun B => B.card ≠ 2)).biUnion id

private lemma regular_step {m L : ℕ} {g : Cell L → Fin m} {Q : Blocks m} {r u : Perm m}
    (hpairs : ∀ B ∈ Q, B.card = 2 → (∃ s, B = hBlock r s) ∨ (∃ s, B = vBlock u s))
    (hE : coversSteps Q g 1 3 eastStep) (hN : coversSteps Q g 0 2 northStep) :
    (∀ p q, eastStep p q → (g p, 1) ∉ exceptionalSlots Q → g q = r (g p)) ∧
    (∀ p q, northStep p q → (g p, 0) ∉ exceptionalSlots Q → g q = u (g p)) := by
  classical
  have hc {p : Cell L} {d : Fin 4} {B : Finset (Slot m)} (hB : B ∈ Q)
      (hz : (g p,d) ∈ B) (hs : (g p,d) ∉ exceptionalSlots Q) : B.card = 2 := by
    by_contra hn
    exact hs (Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hn⟩, hz⟩)
  constructor
  · intro p q h hs
    obtain ⟨B,hB,hz,hw⟩ := hE p q h
    rcases hpairs B hB (hc hB hz hs) with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · simp [hBlock] at hz hw
      rw [hz, hw]
    · simp [vBlock] at hz
  · intro p q h hs
    obtain ⟨B,hB,hz,hw⟩ := hN p q h
    rcases hpairs B hB (hc hB hz hs) with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · simp [hBlock] at hz
    · simp [vBlock] at hz hw
      rw [hz, hw]

/-- The set of disagreements is covered by missing interior labels and two copies of the
exceptional slots, distinguished according to which edge of the northeast walk is exceptional. -/
private theorem square_disagreement_count {m L : ℕ} {g : Cell L → Fin m} {r u : Perm m}
    (S : Finset (Slot m))
    (h : ∀ s : Fin m, (∃ p, inside p ∧ g p = s) →
      (s,1) ∉ S → (s,0) ∉ S → (r s,0) ∉ S → (u s,1) ∉ S →
      u (r s) = r (u s)) :
    disagreements r u ≤ fringe g + 2 * S.card := by
  classical
  let H := Finset.univ.filter (fun s : Fin m => (s,1) ∈ S)
  let V := Finset.univ.filter (fun s : Fin m => (s,0) ∈ S)
  let HR := Finset.univ.filter (fun s : Fin m => (r s,0) ∈ S)
  let VU := Finset.univ.filter (fun s : Fin m => (u s,1) ∈ S)
  let F := Finset.univ.filter (fun s : Fin m => ¬ ∃ p, inside p ∧ g p = s)
  let D := Finset.univ.filter (fun s : Fin m => u (r s) ≠ r (u s))
  have hcover : D ⊆ F ∪ H ∪ V ∪ HR ∪ VU := by
    intro s hs
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [F,H,V,HR,VU,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : ∃ p, inside p ∧ g p = s
    · by_cases hh : (s,1) ∈ S
      · tauto
      by_cases hv : (s,0) ∈ S
      · tauto
      by_cases hrv : (r s,0) ∈ S
      · tauto
      by_cases huh : (u s,1) ∈ S
      · tauto
      exact False.elim (hs (h s hi hh hv hrv huh))
    · tauto
  have hd : disagreements r u = D.card := by
    simp [disagreements,D,Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf : fringe g = F.card := by
    simp [fringe,F,Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hHR : HR.card ≤ V.card := by
    refine Finset.card_le_card_of_injOn r ?_ ?_
    · intro s hs
      simpa [HR,V] using hs
    · intro a _ b _ hab
      exact r.injective hab
  have hVU : VU.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn u ?_ ?_
    · intro s hs
      simpa [VU,H] using hs
    · intro a _ b _ hab
      exact u.injective hab
  let HE : Finset (Slot m) := H.image (fun s => (s,1))
  let VE : Finset (Slot m) := V.image (fun s => (s,0))
  have he : HE.card = H.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg Prod.fst hab
  have ve : VE.card = V.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg Prod.fst hab
  have hdis : Disjoint HE VE := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hw
    have hh : (1 : Fin 4) = 0 := congrArg Prod.snd (ha.trans hb.symm)
    exact (by decide : (1 : Fin 4) ≠ 0) hh
  have hsub : HE ∪ VE ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hs).2
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hs).2
  have hvh : H.card + V.card ≤ S.card := by
    rw [← he, ← ve, ← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card hsub
  have hD := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le F H
  have h₂ := Finset.card_union_le (F ∪ H) V
  have h₃ := Finset.card_union_le (F ∪ H ∪ V) HR
  have h₄ := Finset.card_union_le (F ∪ H ∪ V ∪ HR) VU
  omega

/-- A labelled line following a permutation at each step follows its integer powers between endpoints. -/
private theorem square_line_walk {m L : ℕ} {f : Fin L → Fin m} {v : Perm m}
    (hL : 1 ≤ L) (hstep : ∀ a b : Fin L, b.val = a.val + 1 → f b = v (f a))
    (a b : Fin L) : f b = (v ^ ((b.val : ℤ) - (a.val : ℤ))) (f a) := by
  let z : Fin L := ⟨0, by omega⟩
  have hstart : ∀ n : ℕ, ∀ hn : n < L, f ⟨n, hn⟩ = (v ^ (n : ℤ)) (f z) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp [z]
    | succ n ih =>
      intro hn
      rw [hstep ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl, ih]
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hsplit : (v ^ ((b.val : ℤ) - (a.val : ℤ))) * (v ^ (a.val : ℤ)) = v ^ (b.val : ℤ) := by
    rw [← zpow_add, sub_add_cancel]
  rw [hstart b.val b.isLt, hstart a.val a.isLt]
  rw [← Equiv.Perm.mul_apply, hsplit]

/-- The row and column paths inside a square show transitivity of its step permutations. -/
private theorem square_transitive {m L : ℕ} {g : Cell L → Fin m} {r u : Perm m}
    (hL : 1 ≤ L) (hg : Function.Surjective g)
    (hE : ∀ p q : Cell L, (q.1.val = p.1.val + 1 ∧ q.2 = p.2) → g q = r (g p))
    (hN : ∀ p q : Cell L, (q.2.val = p.2.val + 1 ∧ q.1 = p.1) → g q = u (g p)) :
    IsTransitivePair r u := by
  intro s t
  obtain ⟨p, hp⟩ := hg s
  obtain ⟨q, hq⟩ := hg t
  have hvertical := square_line_walk (f := fun j => g (p.1,j)) (v := u)
    hL (fun a b h => hN (p.1,a) (p.1,b) ⟨h,rfl⟩) p.2 q.2
  have hhorizontal := square_line_walk (f := fun i => g (i,q.2)) (v := r)
    hL (fun a b h => hE (a,q.2) (b,q.2) ⟨h,rfl⟩) p.1 q.1
  refine ⟨(q.1.val : ℤ) - (p.1.val : ℤ), (q.2.val : ℤ) - (p.2.val : ℤ), ?_⟩
  rw [Equiv.Perm.mul_apply, ← hp, ← hq]
  change _ = g (q.1,q.2)
  rw [hhorizontal, hvertical]

/-- Regular arrows along the two routes in an interior unit square give the same northeast label. -/
private theorem square_agreement {m L : ℕ} {g : Cell L → Fin m} {r u : Perm m}
    {S : Finset (Slot m)}
    (hE : ∀ p q, eastStep p q → (g p, 1) ∉ S → g q = r (g p))
    (hN : ∀ p q, northStep p q → (g p, 0) ∉ S → g q = u (g p))
    (s : Fin m) (hi : ∃ p, inside p ∧ g p = s)
    (he : (s,1) ∉ S) (hn : (s,0) ∉ S) (hr : (r s,0) ∉ S) (hu : (u s,1) ∉ S) :
    u (r s) = r (u s) := by
  obtain ⟨p, ⟨_, hx, _, hy⟩, rfl⟩ := hi
  let x : Fin L := ⟨p.1.val + 1, hx⟩
  let y : Fin L := ⟨p.2.val + 1, hy⟩
  have he' := hE p (x, p.2) ⟨rfl, rfl⟩ he
  have hn' := hN p (p.1, y) ⟨rfl, rfl⟩ hn
  have hr' := hN (x,p.2) (x,y) ⟨rfl,rfl⟩ (he' ▸ hr)
  have hu' := hE (p.1,y) (x,y) ⟨rfl,rfl⟩ (hn' ▸ hu)
  rw [he'] at hr'
  rw [hn'] at hu'
  exact hr'.symm.trans hu'

/-- If every label occurs inside and every slot is regular, the square supplies a periodic witness. -/
private theorem square_periodic {c n m L : ℕ} (hL : 1 ≤ L) {T : Tuple c n} {φ : Fin m ↪ Fin n}
    {g : Cell L → Fin m} {r u : Perm m} (hg : Function.Surjective g)
    (hm : squareMatches T φ g) (hi : ∀ s, ∃ p, inside p ∧ g p = s)
    (hcomm : ∀ s, u (r s) = r (u s))
    (hE : ∀ p q, eastStep p q → g q = r (g p))
    (hN : ∀ p q, northStep p q → g q = u (g p)) : IsPeriodicWitness T φ r u := by
  refine ⟨Equiv.ext (fun s => (hcomm s).symm), square_transitive hL hg hE hN, ?_⟩
  intro s
  obtain ⟨p, ⟨_, hx, _, hy⟩, rfl⟩ := hi s
  let e : Cell L := (⟨p.1.val+1, hx⟩, p.2)
  let v : Cell L := (p.1, ⟨p.2.val+1, hy⟩)
  have he : eastStep p e := ⟨rfl,rfl⟩
  have hv : northStep p v := ⟨rfl,rfl⟩
  rw [← hE p e he, ← hN p v hv]
  exact ⟨(hm p e).1 he, (hm p v).2 hv⟩

/-- The observed slot components of a matching square give either a periodic witness
or a monochromatic admissible partition with positive fringe or excess at least two. -/
theorem square_witness_or_partition {c n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (T : Tuple c n) (φ : Fin m ↪ Fin n) (g : Cell L → Fin m)
    (hg : Function.Surjective g) (hmatch : squareMatches T φ g) :
    (∃ r u : Perm m, IsPeriodicWitness T φ r u) ∨
    ∃ Q : Blocks m, admissible Q (fringe g) (excess Q) ∧ monoOn T φ Q ∧
      (1 ≤ fringe g ∨ 2 ≤ excess Q) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨Q, hp, hmono, hraw, hedge, hnorth⟩ := observedComponents T φ g hmatch
  obtain ⟨r,u,hpairs⟩ := completeSquarePairs hp hraw
  have hsing := singles_le_fringe (g := g) hp hedge hnorth
  obtain ⟨hE,hN⟩ := regular_step (g := g) hpairs hedge hnorth
  have hunit := square_agreement hE hN
  have hcount := square_disagreement_count (exceptionalSlots Q) hunit
  have hslots : (exceptionalSlots Q).card ≤ singles Q + 3 * excess Q :=
    square_exceptional_card_le hp
  have hadm : admissible Q (fringe g) (excess Q) :=
    ⟨hp, hsing, rfl, r, u, by omega, hpairs⟩
  by_cases hbad : 1 ≤ fringe g ∨ 2 ≤ excess Q
  · exact Or.inr ⟨Q, hadm, hmono, hbad⟩
  have hf : fringe g = 0 := by omega
  have hs : singles Q = 0 := by omega
  have he := square_excess_zero hp hs (by omega)
  have hreg (z : Slot (k + 1)) : z ∉ exceptionalSlots Q := by
    have hempty : exceptionalSlots Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp only [hempty, Finset.notMem_empty, not_false_eq_true]
  have hi (s : Fin (k + 1)) : ∃ p, inside p ∧ g p = s := by
    by_contra hn
    have hb := (mem_boundaryLabels g s).2 hn
    have hpos := Finset.card_pos.mpr ⟨s, hb⟩
    rw [card_boundaryLabels, hf] at hpos
    omega
  exact Or.inl ⟨r, u, square_periodic hL hg hmatch hi
    (fun s => hunit s (hi s) (hreg _) (hreg _) (hreg _) (hreg _))
    (fun p q h => hE p q h (hreg _)) (fun p q h => hN p q h (hreg _))⟩

end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution {c n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (T : Tuple c n) (φ : Fin m ↪ Fin n) (g : Cell L → Fin m)
    (hg : Function.Surjective g) (hmatch : squareMatches T φ g) :
    (∃ r u : Perm m, IsPeriodicWitness T φ r u) ∨
    ∃ Q : Blocks m, admissible Q (fringe g) (excess Q) ∧ monoOn T φ Q ∧
      (1 ≤ fringe g ∨ 2 ≤ excess Q) :=
  square_witness_or_partition hm hL T φ g hg hmatch
