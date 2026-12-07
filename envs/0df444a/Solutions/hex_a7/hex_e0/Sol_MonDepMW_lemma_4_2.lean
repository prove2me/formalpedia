-- Prove2me | solution 1 for MonDepMW.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:14:22.221479+00:00
-- url     : https://prove2.me/submissions/ffa074f6-153c-4f34-902e-9c6bb25c58f0

import Mathlib
import Definitions.hex_9e.hex_cf.Def_MonDepMW_oneType

set_option autoImplicit false

namespace MonDepMW

open Finset

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The trace of the neighbourhood of `y` on `T`. -/
def row (T : Finset (Fin n)) (y : Fin n) : Finset (Fin n) := T.filter (fun z => G.Adj y z)

lemma row_insert_erase (s : Fin n) (T : Finset (Fin n)) (hs : s ∉ T) (y : Fin n) :
    (row G (insert s T) y).erase s = row G T y := by
  ext z
  simp only [row, mem_erase, mem_filter, mem_insert]
  constructor
  · rintro ⟨hz, h | h, ha⟩
    · exact absurd h hz
    · exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩
    exact ⟨fun e => hs (e ▸ h), Or.inr h, ha⟩

/-- A small subset of `T` determines the traces on `T` of the vertices of `Y`. -/
lemma distinguish (Y T : Finset (Fin n)) :
    ∃ D ⊆ T, D.card ≤ (Y.image (row G T)).card - 1 ∧
      ∀ y ∈ Y, ∀ y' ∈ Y, row G D y = row G D y' → row G T y = row G T y' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, by simp, fun y _ y' _ _ => ?_⟩
    simp [row]
  | @insert s T hs ih =>
    obtain ⟨D, hDT, hDc, hDdet⟩ := ih
    have himg : Y.image (row G T) = (Y.image (row G (insert s T))).image (fun r => r.erase s) := by
      rw [image_image]
      apply image_congr
      intro y _
      simp only [Function.comp]
      rw [row_insert_erase G s T hs]
    have hle : (Y.image (row G T)).card ≤ (Y.image (row G (insert s T))).card := by
      rw [himg]; exact card_image_le
    have hext : ∀ y y', row G T y = row G T y' → (G.Adj y s ↔ G.Adj y' s) →
        row G (insert s T) y = row G (insert s T) y' := by
      intro y y' h1 h2
      ext z
      by_cases hz : z = s
      · subst hz; simp only [row, mem_filter, mem_insert, true_or, true_and]; exact h2
      · have := congrArg (fun r => z ∈ r) h1
        simp only [row, mem_filter, eq_iff_iff] at this
        simp only [row, mem_filter, mem_insert, hz, false_or]
        exact this
    rcases Nat.lt_or_ge (Y.image (row G T)).card (Y.image (row G (insert s T))).card with hlt | hge
    · refine ⟨insert s D, insert_subset_insert s hDT, ?_, ?_⟩
      · have : s ∉ D := fun h => hs (hDT h)
        have hpos : 0 < (Y.image (row G T)).card := by
          rcases Y.eq_empty_or_nonempty with h | h
          · rw [h, image_empty, image_empty] at hlt; simp at hlt
          · exact card_pos.2 (h.image _)
        have := card_insert_le s D
        omega
      · intro y hy y' hy' h
        have hsD : s ∉ D := fun h => hs (hDT h)
        have h1 : row G D y = row G D y' := by
          rw [← row_insert_erase G s D hsD, ← row_insert_erase G s D hsD, h]
        have h2 : G.Adj y s ↔ G.Adj y' s := by
          have := congrArg (fun r => s ∈ r) h
          simpa [row] using this
        exact hext y y' (hDdet y hy y' hy' h1) h2
    · refine ⟨D, hDT.trans (subset_insert _ _), le_trans hDc (by omega), ?_⟩
      intro y hy y' hy' h
      have heq : ((Y.image (row G (insert s T))).image (fun r => r.erase s)).card =
          (Y.image (row G (insert s T))).card := by
        rw [← himg]; omega
      have hinj := card_image_iff.1 heq
      apply hinj (mem_coe.2 (mem_image_of_mem _ hy)) (mem_coe.2 (mem_image_of_mem _ hy'))
      simp only
      rw [row_insert_erase G s T hs, row_insert_erase G s T hs]
      exact hDdet y hy y' hy' h

lemma oneType_iff (S : Finset (Fin n)) (a b : Fin n) :
    (oneType G S) a b ↔ (a = b ∧ a ∈ S) ∨ (a ∉ S ∧ b ∉ S ∧ ∀ s ∈ S, (G.Adj a s ↔ G.Adj b s)) :=
  Iff.rfl

lemma mk_eq_iff (S : Finset (Fin n)) (a b : Fin n) :
    Quotient.mk (oneType G S) a = Quotient.mk (oneType G S) b ↔
      (a = b ∧ a ∈ S) ∨ (a ∉ S ∧ b ∉ S ∧ ∀ s ∈ S, (G.Adj a s ↔ G.Adj b s)) :=
  Quotient.eq

lemma partsHit_eq (P : Setoid (Fin n)) [DecidableEq (Quotient P)] (X : Set (Fin n))
    [Fintype X] : partsHit P X = (X.toFinset.image (Quotient.mk P)).card := by
  unfold partsHit
  rw [← Set.ncard_coe_finset, coe_image, Set.coe_toFinset]

lemma partsHit_lower (S : Finset (Fin n)) (X : Set (Fin n)) (Xf : Finset (Fin n))
    (hXf : ∀ v, v ∈ Xf ↔ v ∈ X) :
    (Xf ∩ S).card + ((Xf.filter (· ∉ S)).image (row G S)).card ≤
      partsHit (oneType G S) X := by
  classical
  rw [partsHit_eq]
  have hXeq : X.toFinset = (Xf ∩ S) ∪ Xf.filter (· ∉ S) := by
    ext v; simp only [Set.mem_toFinset, mem_union, mem_inter, mem_filter, ← hXf]; tauto
  rw [hXeq, image_union, card_union_of_disjoint]
  · apply add_le_add
    · rw [card_image_of_injOn]
      intro a ha b _ h
      rcases (mk_eq_iff G S a b).1 h with h | h
      · exact h.1
      · exact absurd (mem_inter.1 (mem_coe.1 ha)).2 h.1
    · -- the trace factors through the class
      have hrep : ∀ y ∈ Xf.filter (· ∉ S),
          row G S y = row G S (Quotient.mk (oneType G S) y).out := by
        intro y hy
        have hyS := (mem_filter.1 hy).2
        have hrel : (oneType G S) (Quotient.mk (oneType G S) y).out y := Quotient.mk_out y
        rcases hrel with h | h
        · exact absurd (h.1 ▸ h.2) hyS
        · ext z
          simp only [row, mem_filter]
          constructor
          · rintro ⟨hz, ha⟩; exact ⟨hz, (h.2.2 z hz).2 ha⟩
          · rintro ⟨hz, ha⟩; exact ⟨hz, (h.2.2 z hz).1 ha⟩
      calc ((Xf.filter (· ∉ S)).image (row G S)).card
          = (((Xf.filter (· ∉ S)).image (Quotient.mk (oneType G S))).image
              (fun c => row G S c.out)).card := by
            rw [image_image]; congr 1; apply image_congr; intro y hy; exact hrep y hy
        _ ≤ _ := card_image_le
  · rw [disjoint_left]
    intro c hc1 hc2
    rw [mem_image] at hc1 hc2
    obtain ⟨a, ha, rfl⟩ := hc1
    obtain ⟨b, hb, hab⟩ := hc2
    rcases (mk_eq_iff G S b a).1 hab with h | h
    · rw [h.1] at hb; exact (mem_filter.1 hb).2 (mem_inter.1 ha).2
    · exact h.2.1 (mem_inter.1 ha).2

end

theorem lemma_4_2' {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℕ) (hγ : 1 ≤ γ)
    (hG : ∀ A : Finset (Fin n), A.Nonempty → numParts (oneType G A) ≤ γ * A.card)
    (t : ℕ) (ht : 1 ≤ t) (S : Fin t → Finset (Fin n)) (X : Set (Fin n)) :
    partsHit (oneType G (Finset.univ.biUnion S)) X ≤
      γ * ∑ i, partsHit (oneType G (S i)) X := by
  classical
  set Xf : Finset (Fin n) := univ.filter (· ∈ X) with hXf
  set SS := univ.biUnion S with hSS
  have hD : ∀ i, ∃ D ⊆ S i, D.card ≤ ((Xf.filter (· ∉ S i)).image (row G (S i))).card - 1 ∧
      ∀ y ∈ Xf.filter (· ∉ S i), ∀ y' ∈ Xf.filter (· ∉ S i),
        row G D y = row G D y' → row G (S i) y = row G (S i) y' :=
    fun i => distinguish G _ _
  choose D hDS hDc hDdet using hD
  let B : Finset (Fin n) := univ.biUnion (fun i => (Xf ∩ S i) ∪ D i)
  have hBcard : B.card ≤ ∑ i, partsHit (oneType G (S i)) X := by
    calc B.card ≤ ∑ i, ((Xf ∩ S i) ∪ D i).card := card_biUnion_le
      _ ≤ ∑ i, partsHit (oneType G (S i)) X := by
        apply sum_le_sum
        intro i _
        have h1 := partsHit_lower G (S i) X Xf (fun v => by simp [Xf])
        have h2 := card_union_le (Xf ∩ S i) (D i)
        have h3 := hDc i
        omega
  -- B-types determine S-types on X
  have hdet : ∀ u ∈ Xf, ∀ v ∈ Xf, (oneType G B) u v → (oneType G SS) u v := by
    intro u hu v hv huv
    rcases huv with ⟨rfl, _⟩ | ⟨huB, hvB, hadj⟩
    · exact (oneType G SS).iseqv.refl u
    · have hnotS : ∀ w ∈ Xf, w ∉ B → w ∉ SS := by
        intro w hw hwB hwS
        rw [mem_biUnion] at hwS
        obtain ⟨i, _, hi⟩ := hwS
        exact hwB (mem_biUnion.2 ⟨i, mem_univ _, mem_union_left _ (mem_inter.2 ⟨hw, hi⟩)⟩)
      refine Or.inr ⟨hnotS u hu huB, hnotS v hv hvB, ?_⟩
      intro s hs
      rw [mem_biUnion] at hs
      obtain ⟨i, _, hi⟩ := hs
      have huS : u ∉ S i := fun h => hnotS u hu huB (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
      have hvS : v ∉ S i := fun h => hnotS v hv hvB (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
      have hrowD : row G (D i) u = row G (D i) v := by
        ext z
        simp only [row, mem_filter]
        constructor
        · rintro ⟨hz, ha⟩
          exact ⟨hz, (hadj z (mem_biUnion.2 ⟨i, mem_univ _, mem_union_right _ hz⟩)).1 ha⟩
        · rintro ⟨hz, ha⟩
          exact ⟨hz, (hadj z (mem_biUnion.2 ⟨i, mem_univ _, mem_union_right _ hz⟩)).2 ha⟩
      have := hDdet i u (mem_filter.2 ⟨hu, huS⟩) v (mem_filter.2 ⟨hv, hvS⟩) hrowD
      have hmem := congrArg (fun r => s ∈ r) this
      simp only [row, mem_filter, hi, true_and, eq_iff_iff] at hmem
      exact hmem
  -- compare counts
  have hcmp : partsHit (oneType G SS) X ≤ partsHit (oneType G B) X := by
    rw [partsHit_eq, partsHit_eq]
    have hXt : X.toFinset = Xf := by ext v; simp [Xf]
    rw [hXt]
    let rep : Quotient (oneType G B) → Fin n := fun c =>
      if h : ∃ v ∈ Xf, Quotient.mk (oneType G B) v = c then h.choose else c.out
    have hrep : ∀ v ∈ Xf, rep (Quotient.mk (oneType G B) v) ∈ Xf ∧
        (oneType G B) (rep (Quotient.mk (oneType G B) v)) v := by
      intro v hv
      have h : ∃ w ∈ Xf, Quotient.mk (oneType G B) w = Quotient.mk (oneType G B) v := ⟨v, hv, rfl⟩
      simp only [rep, dif_pos h]
      exact ⟨h.choose_spec.1, Quotient.exact h.choose_spec.2⟩
    calc (Xf.image (Quotient.mk (oneType G SS))).card
        = ((Xf.image (Quotient.mk (oneType G B))).image
            (fun c => Quotient.mk (oneType G SS) (rep c))).card := by
          rw [image_image]
          congr 1
          apply image_congr
          intro v hv
          simp only [Function.comp]
          apply Quotient.sound
          have := hrep v hv
          exact (oneType G SS).iseqv.symm (hdet _ this.1 v hv this.2)
      _ ≤ _ := card_image_le
  -- bound for B
  by_cases hB : B.Nonempty
  · calc partsHit (oneType G SS) X ≤ partsHit (oneType G B) X := hcmp
      _ ≤ numParts (oneType G B) := by
        unfold partsHit numParts; exact Set.ncard_le_card _
      _ ≤ γ * B.card := hG B hB
      _ ≤ γ * ∑ i, partsHit (oneType G (S i)) X := Nat.mul_le_mul_left _ hBcard
  · rw [not_nonempty_iff_eq_empty] at hB
    have h1 : partsHit (oneType G B) X ≤ 1 := by
      rw [partsHit_eq]
      apply card_le_one.2
      intro c1 hc1 c2 hc2
      rw [mem_image] at hc1 hc2
      obtain ⟨a, _, rfl⟩ := hc1
      obtain ⟨b, _, rfl⟩ := hc2
      apply Quotient.sound
      right
      rw [hB]
      exact ⟨notMem_empty _, notMem_empty _, fun s hs => absurd hs (notMem_empty _)⟩
    by_cases hX : Xf.Nonempty
    · have hk : 1 ≤ partsHit (oneType G (S ⟨0, by omega⟩)) X := by
        rw [partsHit_eq]
        have hXt : X.toFinset = Xf := by ext v; simp [Xf]
        rw [hXt]
        exact card_pos.2 (hX.image _)
      have hsum : partsHit (oneType G (S ⟨0, by omega⟩)) X ≤ ∑ i, partsHit (oneType G (S i)) X :=
        single_le_sum (f := fun i => partsHit (oneType G (S i)) X) (fun i _ => Nat.zero_le _) (mem_univ _)
      calc partsHit (oneType G SS) X ≤ 1 := hcmp.trans h1
        _ ≤ γ * ∑ i, partsHit (oneType G (S i)) X := by nlinarith
    · rw [not_nonempty_iff_eq_empty] at hX
      have : partsHit (oneType G SS) X = 0 := by
        rw [partsHit_eq]
        have hXt : X.toFinset = Xf := by ext v; simp [Xf]
        rw [hXt, hX, image_empty, card_empty]
      rw [this]; exact Nat.zero_le _

end MonDepMW

open MonDepMW in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℕ) (hγ : 1 ≤ γ)
    (hG : ∀ A : Finset (Fin n), A.Nonempty → numParts (oneType G A) ≤ γ * A.card)
    (t : ℕ) (ht : 1 ≤ t) (S : Fin t → Finset (Fin n)) (X : Set (Fin n)) :
    partsHit (oneType G (Finset.univ.biUnion S)) X ≤
      γ * ∑ i, partsHit (oneType G (S i)) X :=
  lemma_4_2' G γ hγ hG t ht S X

#print axioms solution
