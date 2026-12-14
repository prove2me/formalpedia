-- Prove2me | solution 1 for CycBMWFree.Freeness.sum_squares_updown
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:26:32.908564+00:00
-- url     : https://prove2.me/submissions/c1da5309-b705-4ecc-9eef-11b8299a9eec

import Mathlib
import Definitions.hex_5b.hex_19.Def_CycBMWFree_Freeness_Setting

noncomputable section
open scoped BigOperators

open CycBMWFree.Freeness
open QAlgorithms.Papers.Independent.Support21.P14

namespace P2M_aa42b366

open Classical

/-! ## Basic size facts -/

lemma fst_lt_card {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : c.1 < μ.cells.card := by
  have hsub : (Finset.range (c.1 + 1)).image (fun k => (k, 0)) ⊆ μ.cells := by
    intro d hd
    simp only [Finset.mem_image, Finset.mem_range] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    exact μ.up_left_mem (i2 := c.1) (j2 := c.2) (by omega) (Nat.zero_le _) hc
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at this
  simp at this; omega

lemma snd_lt_card {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : c.2 < μ.cells.card := by
  have hsub : (Finset.range (c.2 + 1)).image (fun k => (0, k)) ⊆ μ.cells := by
    intro d hd
    simp only [Finset.mem_image, Finset.mem_range] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    exact μ.up_left_mem (i2 := c.1) (j2 := c.2) (Nat.zero_le _) (by omega) hc
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at this
  simp at this; omega

lemma finite_yd (N : ℕ) : {μ : YoungDiagram | μ.cells.card ≤ N}.Finite := by
  apply Set.Finite.of_finite_image (f := YoungDiagram.cells)
  · apply ((Finset.range N ×ˢ Finset.range N).powerset.finite_toSet).subset
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro c hc
    have h1 := fst_lt_card hc
    have h2 := snd_lt_card hc
    simp only [Set.mem_setOf_eq] at hμ
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  · intro μ _ ν _ h; exact YoungDiagram.ext h

lemma card_le_mpSize {r : ℕ} (x : Multipartition r) (i : Fin r) : (x i).cells.card ≤ mpSize x :=
  Finset.single_le_sum (f := fun j => (x j).cells.card) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

lemma finite_mp (r N : ℕ) : {x : Multipartition r | mpSize x ≤ N}.Finite := by
  apply (Set.Finite.pi' (fun _ : Fin r => finite_yd N)).subset
  intro x hx i
  simp only [Set.mem_setOf_eq] at hx ⊢
  exact le_trans (card_le_mpSize x i) hx

def bigF (r N : ℕ) : Finset (Multipartition r) := (finite_mp r N).toFinset

lemma mem_bigF {r N : ℕ} {x : Multipartition r} : x ∈ bigF r N ↔ mpSize x ≤ N := by
  simp [bigF]

def bigY (N : ℕ) : Finset YoungDiagram := (finite_yd N).toFinset

lemma mem_bigY {N : ℕ} {μ : YoungDiagram} : μ ∈ bigY N ↔ μ.cells.card ≤ N := by
  simp [bigY]

/-! ## Order and size -/

lemma le_iff {r : ℕ} {x y : Multipartition r} : x ≤ y ↔ ∀ i, (x i).cells ⊆ (y i).cells := by
  simp only [Pi.le_def, YoungDiagram.cells_subset_iff]

lemma mpSize_mono {r : ℕ} {x y : Multipartition r} (h : x ≤ y) : mpSize x ≤ mpSize y :=
  Finset.sum_le_sum fun i _ => Finset.card_le_card (le_iff.1 h i)

lemma eq_of_le_of_mpSize {r : ℕ} {x y : Multipartition r} (h : x ≤ y) (hs : mpSize y ≤ mpSize x) :
    x = y := by
  have hle : ∀ i ∈ Finset.univ, (x i).cells.card ≤ (y i).cells.card :=
    fun i _ => Finset.card_le_card (le_iff.1 h i)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (mpSize_mono h) hs)
  funext i
  exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le (le_iff.1 h i) (heq i (Finset.mem_univ i)).ge)

lemma mpSize_sup_inf {r : ℕ} (x y : Multipartition r) :
    mpSize (x ⊔ y) + mpSize (x ⊓ y) = mpSize x + mpSize y := by
  unfold mpSize
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sup_apply, Pi.inf_apply, YoungDiagram.cells_sup, YoungDiagram.cells_inf]
  exact Finset.card_union_add_card_inter _ _

lemma mpSize_eq_zero {r : ℕ} {x : Multipartition r} : mpSize x = 0 ↔ x = fun _ => ⊥ := by
  constructor
  · intro h
    funext i
    have := card_le_mpSize x i
    apply YoungDiagram.ext
    rw [YoungDiagram.cells_bot]
    exact Finset.card_eq_zero.1 (by omega)
  · rintro rfl; simp [mpSize, YoungDiagram.cells_bot]


/-! ## Covers -/

lemma addsBox_iff {r : ℕ} {mu la : Multipartition r} :
    AddsBox mu la ↔ mu ≤ la ∧ mpSize la = mpSize mu + 1 := by
  constructor
  · rintro ⟨i, hj, hsub, hcard⟩
    have hle : mu ≤ la := by
      rw [le_iff]; intro j
      by_cases hji : j = i
      · subst hji; exact hsub
      · rw [hj j hji]
    refine ⟨hle, ?_⟩
    unfold mpSize
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, (la j).cells.card = ∑ j ∈ Finset.univ.erase i, (mu j).cells.card :=
      Finset.sum_congr rfl (fun j hj' => by rw [hj j (Finset.ne_of_mem_erase hj')])
    omega
  · rintro ⟨hle, hs⟩
    rw [le_iff] at hle
    have hle' : ∀ j, (mu j).cells.card ≤ (la j).cells.card := fun j => Finset.card_le_card (hle j)
    obtain ⟨i, hi⟩ : ∃ i, (mu i).cells.card < (la i).cells.card := by
      by_contra hcon
      push Not at hcon
      have : mpSize la ≤ mpSize mu := Finset.sum_le_sum fun j _ => hcon j
      omega
    unfold mpSize at hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    have h1 : ∑ j ∈ Finset.univ.erase i, (mu j).cells.card ≤ ∑ j ∈ Finset.univ.erase i, (la j).cells.card :=
      Finset.sum_le_sum fun j _ => hle' j
    have h2 : ∑ j ∈ Finset.univ.erase i, (la j).cells.card = ∑ j ∈ Finset.univ.erase i, (mu j).cells.card := by
      omega
    have h3 := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle' j)).1 h2.symm
    refine ⟨i, fun j hji => ?_, hle i, by omega⟩
    exact (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (hle j)
      (h3 j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩)).ge)).symm

def Up {r : ℕ} (x : Multipartition r) : Finset (Multipartition r) :=
  (bigF r (mpSize x + 1)).filter (fun z => x ≤ z ∧ mpSize z = mpSize x + 1)

def Down {r : ℕ} (x : Multipartition r) : Finset (Multipartition r) :=
  (bigF r (mpSize x)).filter (fun y => y ≤ x ∧ mpSize x = mpSize y + 1)

lemma mem_Up {r : ℕ} {x z : Multipartition r} : z ∈ Up x ↔ x ≤ z ∧ mpSize z = mpSize x + 1 := by
  simp only [Up, Finset.mem_filter, mem_bigF]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma mem_Down {r : ℕ} {x y : Multipartition r} : y ∈ Down x ↔ y ≤ x ∧ mpSize x = mpSize y + 1 := by
  simp only [Down, Finset.mem_filter, mem_bigF]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma mem_Up_iff_mem_Down {r : ℕ} {x z : Multipartition r} : z ∈ Up x ↔ x ∈ Down z := by
  rw [mem_Up, mem_Down]

lemma adjacent_iff {r : ℕ} {mu la : Multipartition r} :
    Adjacent mu la ↔ la ∈ Up mu ∨ la ∈ Down mu := by
  unfold Adjacent
  rw [addsBox_iff, addsBox_iff, mem_Up, mem_Down]

/-! ## The diamond bijection -/

lemma sup_eq_of_covers {r : ℕ} {x w z : Multipartition r} (hxz : x ≤ z) (hwz : w ≤ z)
    (hx : mpSize z = mpSize x + 1) (hw : mpSize z = mpSize w + 1) (hne : w ≠ x) :
    x ⊔ w = z ∧ mpSize x = mpSize (x ⊓ w) + 1 := by
  have hle : x ⊔ w ≤ z := sup_le hxz hwz
  have hgt : mpSize x < mpSize (x ⊔ w) := by
    rcases Nat.lt_or_ge (mpSize x) (mpSize (x ⊔ w)) with h | h
    · exact h
    · exfalso
      have := eq_of_le_of_mpSize (le_sup_left : x ≤ x ⊔ w) h
      have hwx : w ≤ x := this ▸ (le_sup_right : w ≤ x ⊔ w)
      exact hne (eq_of_le_of_mpSize hwx (by omega))
  have hsup : x ⊔ w = z := eq_of_le_of_mpSize hle (by have := mpSize_mono hle; omega)
  refine ⟨hsup, ?_⟩
  have := mpSize_sup_inf x w
  rw [hsup] at this
  omega

lemma inf_eq_of_covered {r : ℕ} {x w v : Multipartition r} (hvx : v ≤ x) (hvw : v ≤ w)
    (hx : mpSize x = mpSize v + 1) (hw : mpSize w = mpSize v + 1) (hne : w ≠ x) :
    x ⊓ w = v ∧ mpSize (x ⊔ w) = mpSize x + 1 := by
  have hle : v ≤ x ⊓ w := le_inf hvx hvw
  have hlt : mpSize (x ⊓ w) < mpSize x := by
    rcases Nat.lt_or_ge (mpSize (x ⊓ w)) (mpSize x) with h | h
    · exact h
    · exfalso
      have := eq_of_le_of_mpSize (inf_le_left : x ⊓ w ≤ x) h
      have hxw : x ≤ w := this ▸ (inf_le_right : x ⊓ w ≤ w)
      exact hne (eq_of_le_of_mpSize hxw (by omega)).symm
  have hinf : x ⊓ w = v := (eq_of_le_of_mpSize hle (by omega)).symm
  refine ⟨hinf, ?_⟩
  have := mpSize_sup_inf x w
  rw [hinf] at this
  omega

lemma diamond {r : ℕ} (x : Multipartition r) (f : Multipartition r → ℕ) :
    ∑ z ∈ Up x, ∑ w ∈ (Down z).erase x, f w = ∑ v ∈ Down x, ∑ w ∈ (Up v).erase x, f w := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨x ⊓ p.2, p.2⟩) (fun p _ => ⟨x ⊔ p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase, mem_Up, mem_Down] at hp ⊢
    obtain ⟨⟨hxz, hz⟩, hne, hwz, hw⟩ := hp
    obtain ⟨hsup, hinf⟩ := sup_eq_of_covers hxz hwz hz hw hne
    exact ⟨⟨inf_le_left, hinf⟩, hne, inf_le_right, by omega⟩
  · rintro ⟨v, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase, mem_Up, mem_Down] at hp ⊢
    obtain ⟨⟨hvx, hx⟩, hne, hvw, hw⟩ := hp
    obtain ⟨hinf, hsup⟩ := inf_eq_of_covered hvx hvw hx hw hne
    exact ⟨⟨le_sup_left, hsup⟩, hne, le_sup_right, by omega⟩
  · rintro ⟨z, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase, mem_Up, mem_Down] at hp
    obtain ⟨⟨hxz, hz⟩, hne, hwz, hw⟩ := hp
    obtain ⟨hsup, hinf⟩ := sup_eq_of_covers hxz hwz hz hw hne
    simp only [hsup]
  · rintro ⟨v, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase, mem_Up, mem_Down] at hp
    obtain ⟨⟨hvx, hx⟩, hne, hvw, hw⟩ := hp
    obtain ⟨hinf, hsup⟩ := inf_eq_of_covered hvx hvw hx hw hne
    simp only [hinf]
  · intro p _; rfl


/-! ## Corner counting for a single Young diagram -/

def IA (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.cells.card + 1)).filter (fun i => i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1))

def IR (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range μ.cells.card).filter (fun i => μ.rowLen (i + 1) < μ.rowLen i)

lemma lt_card_of_rowLen_pos {μ : YoungDiagram} {i : ℕ} (h : 0 < μ.rowLen i) : i < μ.cells.card :=
  fst_lt_card (c := (i, 0)) (YoungDiagram.mem_iff_lt_rowLen.2 h)

lemma card_IA (μ : YoungDiagram) : (IA μ).card = (IR μ).card + 1 := by
  have h : IA μ = insert 0 ((IR μ).image Nat.succ) := by
    ext i
    simp only [IA, IR, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hi, h0 | hlt⟩
      · left; exact h0
      · rcases Nat.eq_zero_or_pos i with h | h
        · left; exact h
        · right
          refine ⟨i - 1, ⟨lt_card_of_rowLen_pos (by omega), ?_⟩, by omega⟩
          rw [show i - 1 + 1 = i by omega]; exact hlt
    · rintro (rfl | ⟨j, ⟨hj, hlt⟩, rfl⟩)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (by simpa using hlt)⟩
  rw [h, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Nat.succ_injective]

def addCell (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1) then
    { cells := insert (i, μ.rowLen i) μ.cells
      isLowerSet := by
        intro a b hba ha
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha ⊢
        rcases ha with rfl | ha
        · obtain ⟨b1, b2⟩ := b
          obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hba
          by_cases hb2 : b2 < μ.rowLen i
          · right
            exact (YoungDiagram.mem_cells _).2
              (μ.up_left_mem h1 le_rfl (YoungDiagram.mem_iff_lt_rowLen.2 hb2))
          · have hb2' : b2 = μ.rowLen i := by omega
            by_cases hb1 : b1 = i
            · left; simp [hb1, hb2']
            · right
              rcases h with h0 | hlt
              · omega
              · apply (YoungDiagram.mem_cells _).2
                apply YoungDiagram.mem_iff_lt_rowLen.2
                calc b2 = μ.rowLen i := hb2'
                  _ < μ.rowLen (i - 1) := hlt
                  _ ≤ μ.rowLen b1 := μ.rowLen_anti _ _ (by omega)
        · right; exact μ.isLowerSet hba ha }
  else μ

lemma addCell_cells {μ : YoungDiagram} {i : ℕ} (h : i ∈ IA μ) :
    (addCell μ i).cells = insert (i, μ.rowLen i) μ.cells := by
  simp only [IA, Finset.mem_filter] at h
  simp [addCell, h.2]

lemma notMem_rowLen (μ : YoungDiagram) (i : ℕ) : (i, μ.rowLen i) ∉ μ.cells := by
  intro h
  have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 h)
  omega

def removeCell (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : μ.rowLen (i + 1) < μ.rowLen i then
    { cells := μ.cells.erase (i, μ.rowLen i - 1)
      isLowerSet := by
        intro a b hba ha
        simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at ha ⊢
        refine ⟨μ.isLowerSet hba ha.1, ?_⟩
        rintro rfl
        obtain ⟨a1, a2⟩ := a
        have ha1 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 ha.1)
        obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hba
        apply ha.2
        rcases Nat.eq_or_lt_of_le h1 with h1 | h1
        · subst h1
          simp only [Prod.mk.injEq, true_and]
          omega
        · exfalso
          have := μ.rowLen_anti (i + 1) a1 h1
          omega }
  else μ

lemma removeCell_cells {μ : YoungDiagram} {i : ℕ} (h : i ∈ IR μ) :
    (removeCell μ i).cells = μ.cells.erase (i, μ.rowLen i - 1) := by
  simp only [IR, Finset.mem_filter] at h
  simp [removeCell, h.2]

lemma mem_rowLen_sub {μ : YoungDiagram} {i : ℕ} (h : i ∈ IR μ) : (i, μ.rowLen i - 1) ∈ μ.cells := by
  simp only [IR, Finset.mem_filter] at h
  exact (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))

def Up1 (μ : YoungDiagram) : Finset YoungDiagram :=
  (bigY (μ.cells.card + 1)).filter (fun ν => μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1)

def Down1 (μ : YoungDiagram) : Finset YoungDiagram :=
  (bigY μ.cells.card).filter (fun ν => ν ≤ μ ∧ μ.cells.card = ν.cells.card + 1)

lemma mem_Up1 {μ ν : YoungDiagram} : ν ∈ Up1 μ ↔ μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 := by
  simp only [Up1, Finset.mem_filter, mem_bigY]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma mem_Down1 {μ ν : YoungDiagram} : ν ∈ Down1 μ ↔ ν ≤ μ ∧ μ.cells.card = ν.cells.card + 1 := by
  simp only [Down1, Finset.mem_filter, mem_bigY]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma card_IA_eq (μ : YoungDiagram) : (IA μ).card = (Up1 μ).card := by
  refine Finset.card_bij (fun i _ => addCell μ i) ?_ ?_ ?_
  · intro i hi
    rw [mem_Up1, ← YoungDiagram.cells_subset_iff, addCell_cells hi,
      Finset.card_insert_of_notMem (notMem_rowLen μ i)]
    exact ⟨Finset.subset_insert _ _, rfl⟩
  · intro i hi i' hi' h
    have h1 := congrArg YoungDiagram.cells h
    rw [addCell_cells hi, addCell_cells hi'] at h1
    have h2 : (i, μ.rowLen i) ∈ insert (i', μ.rowLen i') μ.cells := h1 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · exact (Prod.mk.inj h3).1
    · exact absurd h3 (notMem_rowLen μ i)
  · intro ν hν
    rw [mem_Up1, ← YoungDiagram.cells_subset_iff] at hν
    obtain ⟨hsub, hcard⟩ := hν
    have hsd : (ν.cells \ μ.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hsd
    have hcν : c ∈ ν.cells := (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).1
    have hcμ : c ∉ μ.cells := (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).2
    have hνeq : ν.cells = insert c μ.cells := by
      ext d
      constructor
      · intro hd
        by_cases hdμ : d ∈ μ.cells
        · exact Finset.mem_insert_of_mem hdμ
        · have : d ∈ ν.cells \ μ.cells := Finset.mem_sdiff.2 ⟨hd, hdμ⟩
          rw [hc] at this
          rw [Finset.mem_singleton.1 this]; exact Finset.mem_insert_self _ _
      · intro hd
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hcν
        · exact hsub hd
    -- every cell of ν other than c lies in μ
    have hother : ∀ d ∈ ν.cells, d ≠ c → d ∈ μ.cells := by
      intro d hd hdc
      rw [hνeq] at hd
      rcases Finset.mem_insert.1 hd with h | h
      · exact absurd h hdc
      · exact h
    obtain ⟨i, j⟩ := c
    have hj1 : μ.rowLen i ≤ j := by
      by_contra h
      exact hcμ ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega)))
    have hj2 : j ≤ μ.rowLen i := by
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · have hm : (i, j - 1) ∈ ν.cells :=
          (YoungDiagram.mem_cells _).2 (ν.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).1 hcν))
        have := hother _ hm (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega)
        have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 this)
        omega
    have hj : j = μ.rowLen i := le_antisymm hj2 hj1
    have hiA : i ∈ IA μ := by
      simp only [IA, Finset.mem_filter, Finset.mem_range]
      rcases Nat.eq_zero_or_pos i with h | h
      · exact ⟨by omega, Or.inl h⟩
      · have hm : (i - 1, j) ∈ ν.cells :=
          (YoungDiagram.mem_cells _).2 (ν.up_left_mem (by omega) le_rfl ((YoungDiagram.mem_cells _).1 hcν))
        have := hother _ hm (by simp only [ne_eq, Prod.mk.injEq]; omega)
        have hlt := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 this)
        have := lt_card_of_rowLen_pos (μ := μ) (i := i - 1) (by omega)
        exact ⟨by omega, Or.inr (by omega)⟩
    refine ⟨i, hiA, ?_⟩
    apply YoungDiagram.ext
    rw [addCell_cells hiA, hνeq, hj]

lemma card_IR_eq (μ : YoungDiagram) : (IR μ).card = (Down1 μ).card := by
  refine Finset.card_bij (fun i _ => removeCell μ i) ?_ ?_ ?_
  · intro i hi
    rw [mem_Down1, ← YoungDiagram.cells_subset_iff, removeCell_cells hi,
      Finset.card_erase_add_one (mem_rowLen_sub hi)]
    exact ⟨Finset.erase_subset _ _, rfl⟩
  · intro i hi i' hi' h
    have h1 := congrArg YoungDiagram.cells h
    rw [removeCell_cells hi, removeCell_cells hi'] at h1
    by_contra hne
    have h2 : (i, μ.rowLen i - 1) ∈ μ.cells.erase (i', μ.rowLen i' - 1) :=
      Finset.mem_erase.2 ⟨by simp only [ne_eq, Prod.mk.injEq, not_and]; intro h; exact absurd h hne,
        mem_rowLen_sub hi⟩
    rw [← h1] at h2
    exact (Finset.mem_erase.1 h2).1 rfl
  · intro ν hν
    rw [mem_Down1, ← YoungDiagram.cells_subset_iff] at hν
    obtain ⟨hsub, hcard⟩ := hν
    have hsd : (μ.cells \ ν.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hsd
    have hcμ : c ∈ μ.cells := (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).1
    have hcν : c ∉ ν.cells := (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).2
    have hνeq : ν.cells = μ.cells.erase c := by
      ext d
      constructor
      · intro hd
        exact Finset.mem_erase.2 ⟨fun h => hcν (h ▸ hd), hsub hd⟩
      · intro hd
        obtain ⟨hdc, hdμ⟩ := Finset.mem_erase.1 hd
        by_contra hdν
        have : d ∈ μ.cells \ ν.cells := Finset.mem_sdiff.2 ⟨hdμ, hdν⟩
        rw [hc] at this
        exact hdc (Finset.mem_singleton.1 this)
    -- a cell of μ above or right of c cannot be in μ
    have habove : ∀ d ∈ μ.cells, c ≤ d → d = c := by
      intro d hd hcd
      by_contra hdc
      have hdν : d ∈ ν.cells := by rw [hνeq]; exact Finset.mem_erase.2 ⟨hdc, hd⟩
      exact hcν ((YoungDiagram.mem_cells _).2 (ν.isLowerSet hcd ((YoungDiagram.mem_cells _).1 hdν)))
    obtain ⟨i, j⟩ := c
    have hj1 : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hcμ)
    have hj2 : μ.rowLen i ≤ j + 1 := by
      by_contra h
      have hm : (i, j + 1) ∈ μ.cells :=
        (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
      have := habove _ hm (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
      simp only [Prod.mk.injEq] at this; omega
    have hj3 : μ.rowLen (i + 1) ≤ j := by
      by_contra h
      have hm : (i + 1, j) ∈ μ.cells :=
        (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
      have := habove _ hm (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
      simp only [Prod.mk.injEq] at this; omega
    have hiR : i ∈ IR μ := by
      simp only [IR, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_card_of_rowLen_pos (by omega), by omega⟩
    refine ⟨i, hiR, ?_⟩
    apply YoungDiagram.ext
    rw [removeCell_cells hiR, hνeq, show μ.rowLen i - 1 = j by omega]

lemma card_Up1 (μ : YoungDiagram) : (Up1 μ).card = (Down1 μ).card + 1 := by
  rw [← card_IA_eq, ← card_IR_eq, card_IA]


/-! ## Corner counting for multipartitions -/

lemma mpSize_update {r : ℕ} (x : Multipartition r) (i : Fin r) (ν : YoungDiagram) :
    mpSize (Function.update x i ν) + (x i).cells.card = mpSize x + ν.cells.card := by
  unfold mpSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, (Function.update x i ν j).cells.card =
      ∑ j ∈ Finset.univ.erase i, (x j).cells.card :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  omega

lemma card_Up_eq {r : ℕ} (x : Multipartition r) : (Up x).card = ∑ i, (Up1 (x i)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => Function.update x p.1 p.2) ?_ ?_ ?_
  · rintro ⟨i, ν⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Up1] at hp
    rw [mem_Up]
    dsimp only
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hp.1]
      · simp [Function.update_of_ne hj]
    · have := mpSize_update x i ν; omega
  · rintro ⟨i, ν⟩ hp ⟨i', ν'⟩ hp' h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Up1] at hp hp'
    by_cases hii : i = i'
    · subst hii
      have := congrFun h i
      simp only [Function.update_self] at this
      subst this; rfl
    · exfalso
      have := congrFun h i
      simp only [Function.update_self, Function.update_of_ne hii] at this
      rw [this] at hp; omega
  · intro z hz
    rw [mem_Up, ← addsBox_iff] at hz
    obtain ⟨i, hj, hsub, hcard⟩ := hz
    refine ⟨⟨i, z i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Up1, ← YoungDiagram.cells_subset_iff]
      exact ⟨hsub, hcard⟩
    · funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hj j hji]

lemma card_Down_eq {r : ℕ} (x : Multipartition r) : (Down x).card = ∑ i, (Down1 (x i)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => Function.update x p.1 p.2) ?_ ?_ ?_
  · rintro ⟨i, ν⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Down1] at hp
    rw [mem_Down]
    dsimp only
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp [hp.1]
      · simp [Function.update_of_ne hj]
    · have := mpSize_update x i ν; omega
  · rintro ⟨i, ν⟩ hp ⟨i', ν'⟩ hp' h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Down1] at hp hp'
    by_cases hii : i = i'
    · subst hii
      have := congrFun h i
      simp only [Function.update_self] at this
      subst this; rfl
    · exfalso
      have := congrFun h i
      simp only [Function.update_self, Function.update_of_ne hii] at this
      rw [this] at hp; omega
  · intro y hy
    rw [mem_Down, ← addsBox_iff] at hy
    obtain ⟨i, hj, hsub, hcard⟩ := hy
    refine ⟨⟨i, y i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_Down1, ← YoungDiagram.cells_subset_iff]
      exact ⟨hsub, hcard⟩
    · funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, (hj j hji).symm]

lemma card_Up {r : ℕ} (x : Multipartition r) : (Up x).card = (Down x).card + r := by
  rw [card_Up_eq, card_Down_eq]
  simp only [card_Up1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-! ## Chain counts and the key identity -/

def bot (r : ℕ) : Multipartition r := fun _ => ⊥

lemma Down_eq_empty {r : ℕ} {x : Multipartition r} (h : mpSize x = 0) : Down x = ∅ := by
  ext y; simp only [mem_Down, Finset.notMem_empty, iff_false]; omega

def E (r : ℕ) : ℕ → Multipartition r → ℕ
  | 0, x => if x = bot r then 1 else 0
  | k+1, x => ∑ y ∈ Down x, E r k y

lemma key_step {r : ℕ} (k : ℕ) (x : Multipartition r)
    (hB : ∑ v ∈ Down x, ∑ w ∈ Up v, E r k w = k * r * E r k x) :
    ∑ z ∈ Up x, E r (k+1) z = (k+1) * r * E r k x := by
  have h1 : ∑ z ∈ Up x, E r (k+1) z =
      (Up x).card * E r k x + ∑ z ∈ Up x, ∑ w ∈ (Down z).erase x, E r k w := by
    simp only [E]
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [one_mul, Finset.add_sum_erase _ _ (mem_Up_iff_mem_Down.1 hz)]
  have h2 : ∑ v ∈ Down x, ∑ w ∈ Up v, E r k w =
      (Down x).card * E r k x + ∑ v ∈ Down x, ∑ w ∈ (Up v).erase x, E r k w := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [one_mul, Finset.add_sum_erase _ _ (mem_Up_iff_mem_Down.2 hv)]
  rw [h1, diamond, card_Up]
  rw [h2] at hB
  nlinarith

lemma key {r : ℕ} (k : ℕ) : ∀ x : Multipartition r, mpSize x = k →
    ∑ z ∈ Up x, E r (k+1) z = (k+1) * r * E r k x := by
  induction k with
  | zero =>
    intro x hx
    apply key_step
    rw [Down_eq_empty hx]; simp
  | succ k ih =>
    intro x hx
    apply key_step
    rw [Finset.sum_congr rfl fun v hv => ih v (by rw [mem_Down] at hv; omega)]
    rw [← Finset.mul_sum]
    simp only [E]

/-! ## Walk counts -/

def W (r : ℕ) : ℕ → Multipartition r → ℕ
  | 0, x => if x = bot r then 1 else 0
  | m+1, x => ∑ y ∈ Down x, W r m y + ∑ z ∈ Up x, W r m z

def cc (r : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => (if k = 0 then 0 else cc r m (k - 1)) + (k + 1) * r * cc r m (k + 1)

lemma mpSize_bot (r : ℕ) : mpSize (bot r) = 0 := mpSize_eq_zero.2 rfl

lemma W_eq {r : ℕ} (m : ℕ) : ∀ x : Multipartition r, W r m x = cc r m (mpSize x) * E r (mpSize x) x := by
  induction m with
  | zero =>
    intro x
    simp only [W, cc]
    by_cases hx : x = bot r
    · subst hx; simp [mpSize_bot, E]
    · have : mpSize x ≠ 0 := fun h => hx (mpSize_eq_zero.1 h)
      simp [hx, this]
  | succ m ih =>
    intro x
    simp only [W]
    have hD : ∑ y ∈ Down x, W r m y = cc r m (mpSize x - 1) * ∑ y ∈ Down x, E r (mpSize x - 1) y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      rw [mem_Down] at hy; rw [ih y, show mpSize y = mpSize x - 1 by omega]
    have hU : ∑ z ∈ Up x, W r m z = cc r m (mpSize x + 1) * ∑ z ∈ Up x, E r (mpSize x + 1) z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
      rw [mem_Up] at hz; rw [ih z, show mpSize z = mpSize x + 1 by omega]
    rw [hD, hU, key (mpSize x) x rfl]
    simp only [cc]
    rcases Nat.eq_zero_or_pos (mpSize x) with h | h
    · rw [Down_eq_empty h, h]; simp; ring
    · have hE : E r (mpSize x) x = ∑ y ∈ Down x, E r (mpSize x - 1) y := by
        obtain ⟨k, hk⟩ : ∃ k, mpSize x = k + 1 := ⟨mpSize x - 1, by omega⟩
        rw [hk]; simp [E]
      rw [← hE, if_neg (by omega)]; ring

/-! ## The coefficients -/

lemma cc_lt {r : ℕ} (m : ℕ) : ∀ k, m < k → cc r m k = 0 := by
  induction m with
  | zero => intro k hk; simp only [cc]; rw [if_neg (by omega)]
  | succ m ih =>
    intro k hk; simp only [cc]
    rw [if_neg (by omega), ih (k-1) (by omega), ih (k+1) (by omega)]; simp

lemma cc_diag {r : ℕ} (k : ℕ) : cc r k k = 1 := by
  induction k with
  | zero => simp [cc]
  | succ k ih =>
    simp only [cc]
    rw [if_neg (by omega), show k + 1 - 1 = k by omega, ih, cc_lt k (k+1+1) (by omega)]; simp

lemma cc_main {r : ℕ} (j : ℕ) : ∀ k, cc r (k + 2 * j) k * (k.factorial * j.factorial * 2 ^ j) =
    (k + 2 * j).factorial * r ^ j := by
  induction j with
  | zero => intro k; simp [cc_diag]
  | succ j ihj =>
    intro k
    induction k with
    | zero =>
      have h := ihj 1
      have hc : cc r (0 + 2 * (j + 1)) 0 = r * cc r (1 + 2 * j) 1 := by
        rw [show 0 + 2 * (j+1) = (1 + 2 * j) + 1 by ring]; simp [cc]
      rw [hc, show (0 + 2 * (j + 1)) = (1 + 2 * j) + 1 by ring, Nat.factorial_succ (1 + 2 * j),
        Nat.factorial_succ j, pow_succ]
      have h' : cc r (1 + 2 * j) 1 * (j.factorial * 2 ^ j) = (1 + 2 * j).factorial * r ^ j := by
        simpa using h
      calc r * cc r (1 + 2 * j) 1 * (Nat.factorial 0 * ((j + 1) * j.factorial) * (2 ^ j * 2))
          = 2 * (j + 1) * r * (cc r (1 + 2 * j) 1 * (j.factorial * 2 ^ j)) := by
            simp only [Nat.factorial_zero]; ring
        _ = 2 * (j + 1) * r * ((1 + 2 * j).factorial * r ^ j) := by rw [h']
        _ = _ := by ring
    | succ k ihk =>
      have hc : cc r ((k + 1) + 2 * (j + 1)) (k + 1) =
          cc r (k + 2 * (j + 1)) k + (k + 1 + 1) * r * cc r ((k + 2) + 2 * j) (k + 2) := by
        rw [show (k + 1) + 2 * (j + 1) = (k + 2 * (j + 1)) + 1 by ring]
        simp only [cc]
        rw [if_neg (by omega), show k + 1 - 1 = k by omega, show k + 2 * (j + 1) = (k + 2) + 2 * j by ring]
      have h2 := ihj (k + 2)
      rw [show (k + 2) + 2 * j = k + 2 * (j + 1) by ring] at h2
      rw [hc, show (k + 2) + 2 * j = k + 2 * (j + 1) by ring]
      rw [show (k + 1) + 2 * (j + 1) = (k + 2 * (j + 1)) + 1 by ring]
      set N := k + 2 * (j + 1) with hN
      set A := cc r N k
      set B := cc r N (k + 2)
      calc (A + (k + 1 + 1) * r * B) * ((k + 1).factorial * (j + 1).factorial * 2 ^ (j + 1))
          = (k + 1) * (A * (k.factorial * (j + 1).factorial * 2 ^ (j + 1))) +
            2 * (j + 1) * r * (B * ((k + 2).factorial * j.factorial * 2 ^ j)) := by
            simp only [Nat.factorial_succ, pow_succ]; ring
        _ = (k + 1) * (N.factorial * r ^ (j + 1)) + 2 * (j + 1) * r * (N.factorial * r ^ j) := by
            rw [ihk, h2]
        _ = (N + 1).factorial * r ^ (j + 1) := by
            rw [Nat.factorial_succ, hN]; ring

lemma cc_two_mul {r : ℕ} (n : ℕ) : cc r (2 * n) 0 = r ^ n * Nat.doubleFactorial (2 * n - 1) := by
  have h := cc_main (r := r) n 0
  rw [zero_add] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [cc]
  · have hf : (2 * n).factorial = 2 ^ n * n.factorial * Nat.doubleFactorial (2 * n - 1) := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.doubleFactorial_two_mul] at this
      exact this
    rw [hf] at h
    simp only [Nat.factorial_zero, one_mul] at h
    have hpos : 0 < n.factorial * 2 ^ n := by positivity
    have : cc r (2 * n) 0 * (n.factorial * 2 ^ n) =
        r ^ n * Nat.doubleFactorial (2 * n - 1) * (n.factorial * 2 ^ n) := by
      rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos this


/-! ## Up-down tableaux are counted by `W` -/

lemma inGamma_step {r m : ℕ} {x y : Multipartition r} (hy : InGamma m y)
    (hxy : y ∈ Down x ∨ y ∈ Up x) : InGamma (m+1) x := by
  unfold InGamma at *
  rcases hxy with h | h
  · rw [mem_Down] at h; omega
  · rw [mem_Up] at h; omega

lemma adj_iff' {r : ℕ} {x y : Multipartition r} : Adjacent y x ↔ y ∈ Down x ∨ y ∈ Up x := by
  rw [adjacent_iff, mem_Up_iff_mem_Down (x := y) (z := x), ← mem_Up_iff_mem_Down (x := x) (z := y)]

def stepEquiv {r : ℕ} (m : ℕ) (x : Multipartition r) :
    UpDown r (m+1) x ≃ Σ y : ↥(Down x ∪ Up x), UpDown r m y.1 where
  toFun t := ⟨⟨t.1 (Fin.last m).castSucc, by
      have h := t.2.2.2.2 (Fin.last m)
      rw [Fin.succ_last, t.2.2.2.1, adj_iff'] at h
      exact Finset.mem_union.2 h⟩,
    ⟨Fin.init t.1, fun i => t.2.1 i.castSucc,
      t.2.2.1,
      rfl,
      fun i => t.2.2.2.2 i.castSucc⟩⟩
  invFun p := ⟨Fin.snoc (α := fun _ => Multipartition r) p.2.1 x, by
    obtain ⟨⟨y, hy⟩, s⟩ := p
    have hy' : y ∈ Down x ∨ y ∈ Up x := Finset.mem_union.1 hy
    have hsl : s.1 (Fin.last m) = y := s.2.2.2.1
    refine ⟨fun i => ?_, ?_, Fin.snoc_last _ _, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
        exact inGamma_step (hsl ▸ s.2.1 (Fin.last m)) hy'
      · simp only [Fin.snoc_castSucc, Fin.coe_castSucc]
        exact s.2.1 j
    · have : (0 : Fin (m + 1 + 1)) = Fin.castSucc 0 := rfl
      rw [this, Fin.snoc_castSucc]; exact s.2.2.1
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hsl]
        exact adj_iff'.2 hy'
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact s.2.2.2.2 j⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact t.2.2.2.1.symm
    · simp only [Fin.snoc_castSucc, Fin.init]
  right_inv p := by
    obtain ⟨⟨y, hy⟩, s⟩ := p
    apply Sigma.subtype_ext
    · apply Subtype.ext
      simp only [Fin.snoc_castSucc]
      exact s.2.2.2.1
    · simp only [Fin.init_snoc]

lemma subsingleton_UpDown_zero {r : ℕ} (x : Multipartition r) : Subsingleton (UpDown r 0 x) := by
  constructor
  intro a b
  apply Subtype.ext
  funext i
  rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, a.2.2.1, b.2.2.1]

lemma card_UpDown_zero {r : ℕ} (x : Multipartition r) : Nat.card (UpDown r 0 x) = W r 0 x := by
  simp only [W]
  by_cases hx : x = bot r
  · subst hx
    rw [if_pos rfl, Nat.card_eq_one_iff_unique]
    refine ⟨subsingleton_UpDown_zero _, ⟨⟨fun _ => bot r, fun i => ?_, rfl, rfl, fun i => i.elim0⟩⟩⟩
    have : i.val = 0 := by have := i.isLt; omega
    simp only [InGamma, this, mpSize_bot]
    exact ⟨le_rfl, trivial⟩
  · rw [if_neg hx, Nat.card_eq_zero]
    left
    constructor
    intro t
    apply hx
    have h1 := t.2.2.1
    have h2 := t.2.2.2.1
    rw [← h2]; exact h1

lemma finite_and_card {r : ℕ} (m : ℕ) :
    ∀ x : Multipartition r, Finite (UpDown r m x) ∧ Nat.card (UpDown r m x) = W r m x := by
  induction m with
  | zero => intro x; haveI := subsingleton_UpDown_zero x; exact ⟨Finite.of_subsingleton, card_UpDown_zero x⟩
  | succ m ih =>
    intro x
    haveI : ∀ y : ↥(Down x ∪ Up x), Finite (UpDown r m y.1) := fun y => (ih y.1).1
    refine ⟨Finite.of_equiv _ (stepEquiv m x).symm, ?_⟩
    rw [Nat.card_congr (stepEquiv m x), Nat.card_sigma]
    simp only [(ih _).2]
    rw [Finset.sum_coe_sort (Down x ∪ Up x) (fun y => W r m y)]
    rw [Finset.sum_union (Finset.disjoint_left.2 fun y hD hU => by
      rw [mem_Down] at hD; rw [mem_Up] at hU; omega)]
    rfl

lemma inGamma_of_W_ne_zero {r m : ℕ} {x : Multipartition r} (h : W r m x ≠ 0) : InGamma m x := by
  rw [← (finite_and_card m x).2] at h
  obtain ⟨t⟩ := (Nat.card_ne_zero.1 h).1
  have := t.2.1 (Fin.last m)
  rw [t.2.2.2.1] at this
  simpa using this

/-! ## Gram swap -/

lemma swap1 {r : ℕ} (N a b : ℕ) (ha : a ≤ N) :
    ∑ x ∈ bigF r N, ∑ y ∈ Down x, W r a x * W r b y =
      ∑ x ∈ bigF r N, ∑ z ∈ Up x, W r a z * W r b x := by
  rw [Finset.sum_comm' (t' := bigF r N) (s' := fun y => (Up y).filter (· ∈ bigF r N))]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter_of_ne]
    intro z _ hne
    rw [mem_bigF]
    exact le_trans (inGamma_of_W_ne_zero (left_ne_zero_of_mul hne)).1 ha
  · intro x y
    simp only [Finset.mem_filter, mem_bigF, mem_Down, mem_Up]
    constructor
    · intro h; refine ⟨⟨⟨h.2.1, h.2.2⟩, h.1⟩, ?_⟩; omega
    · intro h; exact ⟨h.1.2, h.1.1.1, h.1.1.2⟩

lemma swap2 {r : ℕ} (N a b : ℕ) (hb : b ≤ N) :
    ∑ x ∈ bigF r N, ∑ z ∈ Up x, W r a x * W r b z =
      ∑ x ∈ bigF r N, ∑ y ∈ Down x, W r a y * W r b x := by
  have : ∀ x ∈ bigF r N, ∑ z ∈ Up x, W r a x * W r b z =
      ∑ z ∈ (Up x).filter (· ∈ bigF r N), W r a x * W r b z := by
    intro x _; rw [Finset.sum_filter_of_ne]; intro z _ hne; rw [mem_bigF]
    exact le_trans (inGamma_of_W_ne_zero (right_ne_zero_of_mul hne)).1 hb
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_comm' (t' := bigF r N) (s' := fun z => Down z)]
  intro x z
  simp only [Finset.mem_filter, mem_bigF, mem_Down, mem_Up]
  constructor
  · intro h; exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.2.2⟩
  · intro h; exact ⟨by omega, ⟨h.1.1, h.1.2⟩, h.2⟩

lemma G_swap {r : ℕ} (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    ∑ x ∈ bigF r N, W r a x * W r (b+1) x = ∑ x ∈ bigF r N, W r (a+1) x * W r b x := by
  simp only [W, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  rw [swap1 N a b ha, swap2 N a b hb, add_comm]

lemma G_shift {r : ℕ} (N a : ℕ) : ∀ i b, i ≤ b → a + b ≤ N →
    ∑ x ∈ bigF r N, W r a x * W r b x = ∑ x ∈ bigF r N, W r (a + i) x * W r (b - i) x := by
  intro i
  induction i with
  | zero => intro b _ _; simp
  | succ i ih =>
    intro b hib hab
    rw [ih b (by omega) hab]
    have := G_swap (r := r) N (a + i) (b - i - 1) (by omega) (by omega)
    rw [show b - i = (b - i - 1) + 1 by omega, this, show a + (i+1) = a + i + 1 by ring,
      show b - (i+1) = b - i - 1 by omega]

/-! ## Main theorem -/

theorem main (r n : ℕ) :
    Nat.card (Σ la : Gamma r n, UpDown r n la.1 × UpDown r n la.1) = rankN r n := by
  haveI hfin : ∀ m (x : Multipartition r), Finite (UpDown r m x) :=
    fun m x => (finite_and_card m x).1
  haveI : Finite (Gamma r n) := by
    have : Set.Finite {la : Multipartition r | InGamma n la} :=
      (finite_mp r n).subset (fun la h => h.1)
    exact this.to_subtype
  letI : Fintype (Gamma r n) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, (finite_and_card n _).2]
  have h1 : ∑ la : Gamma r n, W r n la.1 * W r n la.1 =
      ∑ x ∈ (bigF r n).filter (InGamma n), W r n x * W r n x := by
    symm
    apply Finset.sum_subtype
    intro x
    simp only [Finset.mem_filter, mem_bigF]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [h1, Finset.sum_filter_of_ne (fun x _ hne => inGamma_of_W_ne_zero (left_ne_zero_of_mul hne))]
  have h2 : ∑ x ∈ bigF r n, W r n x * W r n x = ∑ x ∈ bigF r (2 * n), W r n x * W r n x := by
    apply Finset.sum_subset
    · intro x hx; rw [mem_bigF] at hx ⊢; omega
    · intro x _ hx
      rw [mem_bigF] at hx
      have : W r n x = 0 := by
        by_contra hne
        exact hx (inGamma_of_W_ne_zero hne).1
      rw [this, zero_mul]
  rw [h2, G_shift (2 * n) n n n le_rfl (by omega), Nat.sub_self, ← two_mul]
  simp only [W, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_bigF, mpSize_bot]
  rw [if_pos (Nat.zero_le _), W_eq, mpSize_bot, cc_two_mul]
  simp [E, rankN]

end P2M_aa42b366

theorem solution (r n : ℕ) (hr : 0 < r) :
    Nat.card (Σ la : Gamma r n, UpDown r n la.1 × UpDown r n la.1) = rankN r n :=
  P2M_aa42b366.main r n
