-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P27.remark11
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:04:56.651122+00:00
-- url     : https://prove2.me/submissions/3bfa309e-8514-4c2d-a49b-e9aed4a493ac

import Definitions.hex_02.hex_85.Def_QAlgorithms_Papers_Independent_Extend50_P27
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open scoped Matrix
open QAlgorithms.Schur

namespace QAlgorithms.Papers.Independent.Extend50.P27
attribute [local instance] Classical.propDecidable

private theorem colLen_le_of_le {a b : YoungDiagram} (h : a ≤ b) :
    a.colLen 0 ≤ b.colLen 0 := by
  rw [a.colLen_eq_card, b.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

private theorem pred_of_card {a : YoungDiagram} {d N : ℕ}
    (mu : Partition d N) (hN : 0 < N) (hle : a ≤ mu.val) :
    Predecessor a mu.val ↔ a.card = N - 1 := by
  unfold Predecessor
  have h := Finset.card_sdiff_of_subset hle
  change (mu.val.cells \ a.cells).card = mu.val.card - a.card at h
  rw [mu.property.1] at h
  simp only [YoungDiagram.cells_subset_iff, hle, true_and, h]
  have hleCard : a.card ≤ N := mu.property.1 ▸ Finset.card_le_card hle
  omega

private theorem gramEntry_count {d N : ℕ} (mu nu : Partition d N) :
    columnGram d N mu nu =
      ((Finset.univ.filter fun a : Partition d (N - 1) =>
        Predecessor a.val mu.val ∧ Predecessor a.val nu.val).card : ℝ) := by
  unfold columnGram
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro a _
  unfold incidence
  by_cases hm : Predecessor a.val mu.val <;>
    by_cases hn : Predecessor a.val nu.val <;> simp [hm, hn]

private theorem gramEntry_eq_of_ne {d N : ℕ} (hN : 0 < N)
    (mu nu : Partition d N) (hne : mu ≠ nu) :
    columnGram d N mu nu = teleportEntry mu.val nu.val := by
  rw [gramEntry_count]
  have hneval : mu.val ≠ nu.val := fun h => hne (Subtype.ext h)
  simp only [teleportEntry, hneval, if_false]
  let s := Finset.univ.filter fun a : Partition d (N - 1) =>
        Predecessor a.val mu.val ∧ Predecessor a.val nu.val
  change (s.card : ℝ) = _
  have aux (a : Partition d (N - 1)) (ha : a ∈ s) :
      a.val = mu.val ⊓ nu.val := by
    have ha := (Finset.mem_filter.mp ha).2
    have hle : a.val ≤ mu.val ⊓ nu.val := le_inf ha.1.1 ha.2.1
    by_contra hn
    have hlt := Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr (lt_of_le_of_ne hle hn))
    have hlt' : mu.val ⊓ nu.val < mu.val := by
      apply lt_of_le_of_ne inf_le_left
      intro h
      have hmn : mu.val ≤ nu.val := h ▸ inf_le_right
      exact hneval (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hmn
        (by change nu.val.card ≤ mu.val.card; rw [nu.property.1, mu.property.1])))
    have hc := Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr hlt')
    change a.val.card < (mu.val ⊓ nu.val).card at hlt
    change (mu.val ⊓ nu.val).card < mu.val.card at hc
    rw [a.property.1] at hlt
    rw [mu.property.1] at hc
    omega
  have hleft : mu.val.cells \ (mu.val ⊓ nu.val).cells = mu.val.cells \ nu.val.cells := by
    ext x
    simp [YoungDiagram.cells_inf]
  have hright : nu.val.cells \ (mu.val ⊓ nu.val).cells = nu.val.cells \ mu.val.cells := by
    ext x
    simp [YoungDiagram.cells_inf]
  by_cases hb : BoxMove mu.val nu.val
  · let a : Partition d (N - 1) := ⟨mu.val ⊓ nu.val, by
      constructor
      · have h := Finset.card_sdiff_of_subset (show (mu.val ⊓ nu.val).cells ⊆ mu.val.cells from inf_le_left)
        rw [hleft, hb.2.1] at h
        change 1 = mu.val.card - (mu.val ⊓ nu.val).card at h
        rw [mu.property.1] at h
        omega
      · exact (colLen_le_of_le inf_le_left).trans mu.property.2⟩
    have ha : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 
      (pred_of_card mu hN inf_le_left).mpr a.property.1,
      (pred_of_card nu hN inf_le_right).mpr a.property.1⟩
    have hs : s = {a} := by
      ext b
      simp only [Finset.mem_singleton]
      exact ⟨fun hb => Subtype.ext (aux b hb), fun hb => hb ▸ ha⟩
    simp [hb, hs]
  · have hs : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hh := (Finset.mem_filter.mp ha).2
      rw [aux a ha] at hh
      exact hb ⟨hneval, hleft ▸ hh.1.2, hright ▸ hh.2.2⟩
    simp [hb, hs]

private def corner {d N : ℕ} (mu : Partition d N) (i : ℕ) : ℕ × ℕ :=
  (i, mu.val.rowLen i - 1)

private theorem corner_mem {d N : ℕ} (mu : Partition d N) {i : ℕ}
    (hi : mu.val.rowLen (i+1) < mu.val.rowLen i) : corner mu i ∈ mu.val := by
  rw [corner, YoungDiagram.mem_iff_lt_rowLen]
  omega

private theorem corner_maximal {d N : ℕ} (mu : Partition d N) {i : ℕ}
    (hi : mu.val.rowLen (i+1) < mu.val.rowLen i)
    {x : ℕ × ℕ} (hx : x ∈ mu.val) (hl : corner mu i ≤ x) : x = corner mu i := by
  obtain ⟨x, y⟩ := x
  obtain ⟨hix, hjy⟩ := Prod.mk_le_mk.mp hl
  have hy := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hl1 := mu.val.rowLen_anti i x hix
  have hx' : x = i := by
    by_contra hne
    have hl2 := mu.val.rowLen_anti (i+1) x (by omega)
    omega
  subst x
  congr 1
  omega

private def removeCorner {d N : ℕ} (mu : Partition d N) {i : ℕ}
    (hi : mu.val.rowLen (i+1) < mu.val.rowLen i) : Partition d (N - 1) :=
  let a : YoungDiagram := ⟨mu.val.cells.erase (corner mu i), by
    intro x y hxy hy
    have hy' := Finset.mem_erase.mp hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, mu.val.isLowerSet hxy hy'.2⟩
    intro he
    exact hy'.1 (corner_maximal mu hi hy'.2 (he ▸ hxy))⟩
  ⟨a, by
    constructor
    · change (mu.val.cells.erase (corner mu i)).card = N - 1
      rw [Finset.card_erase_of_mem (corner_mem mu hi)]
      exact congrArg (· - 1) mu.property.1
    · exact (colLen_le_of_le (a := a) (b := mu.val) (Finset.erase_subset _ _)).trans mu.property.2⟩

private theorem removeCorner_pred {d N : ℕ} (mu : Partition d N) (hN : 0 < N)
    {i : ℕ} (hi : mu.val.rowLen (i+1) < mu.val.rowLen i) :
    Predecessor (removeCorner mu hi).val mu.val :=
  (pred_of_card mu hN (Finset.erase_subset _ _)).mpr (removeCorner mu hi).property.1

private theorem removeCorner_surj {d N : ℕ} (mu : Partition d N)
    (a : Partition d (N - 1)) (ha : Predecessor a.val mu.val) :
    ∃ (i : ℕ) (hi : mu.val.rowLen (i+1) < mu.val.rowLen i),
      i < mu.val.card ∧ removeCorner mu hi = a := by
  obtain ⟨⟨i, j⟩, hi⟩ := Finset.card_eq_one.mp ha.2
  have hb := Finset.mem_sdiff.mp (show (i,j) ∈ mu.val.cells \ a.val.cells by simp [hi])
  have hij := YoungDiagram.mem_iff_lt_rowLen.mp hb.1
  have horiz : ¬ (i, j+1) ∈ mu.val := by
    intro h
    have hn : (i, j+1) ∉ a.val.cells := fun h' =>
      hb.2 (a.val.up_left_mem le_rfl (by omega) h')
    have he : (i,j+1) ∈ mu.val.cells \ a.val.cells := Finset.mem_sdiff.mpr ⟨h, hn⟩
    rw [hi, Finset.mem_singleton] at he
    exact Nat.succ_ne_self _ (congrArg Prod.snd he)
  have vert : ¬ (i+1, j) ∈ mu.val := by
    intro h
    have hn : (i+1,j) ∉ a.val.cells := fun h' =>
      hb.2 (a.val.up_left_mem (by omega) le_rfl h')
    have he : (i+1,j) ∈ mu.val.cells \ a.val.cells := Finset.mem_sdiff.mpr ⟨h, hn⟩
    rw [hi, Finset.mem_singleton] at he
    exact Nat.succ_ne_self _ (congrArg Prod.fst he)
  rw [YoungDiagram.mem_iff_lt_rowLen] at horiz vert
  have hdrop : mu.val.rowLen (i+1) < mu.val.rowLen i := by omega
  refine ⟨i, hdrop, mu.property.1.symm ▸ (partition_cell_bound mu hb.1).1, ?_⟩
  have hcorner : corner mu i = (i,j) := by
    unfold corner
    congr 1
    omega
  apply Subtype.ext
  apply YoungDiagram.ext
  change mu.val.cells.erase (corner mu i) = a.val.cells
  rw [hcorner]
  ext x
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hn, hm⟩
    by_contra h
    have hx : x ∈ mu.val.cells \ a.val.cells := Finset.mem_sdiff.mpr ⟨hm, h⟩
    rw [hi, Finset.mem_singleton] at hx
    exact hn hx
  · intro h
    exact ⟨fun he => hb.2 (he ▸ h), ha.1 h⟩

private theorem gramEntry_eq_of_eq {d N : ℕ} (hN : 0 < N) (mu : Partition d N) :
    columnGram d N mu mu = teleportEntry mu.val mu.val := by
  rw [gramEntry_count]
  simp only [and_self, teleportEntry, removableCount]
  congr 1
  symm
  apply Finset.card_bij (fun i hi =>
    removeCorner mu (Finset.mem_filter.mp hi).2)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, removeCorner_pred mu hN _⟩
  · intro i hi j hj he
    have he' : mu.val.cells.erase (corner mu i) = mu.val.cells.erase (corner mu j) :=
      congrArg (fun a : Partition d (N - 1) => a.val.cells) he
    by_contra hne
    have hm : corner mu i ∈ mu.val.cells.erase (corner mu j) :=
      Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h), corner_mem mu (Finset.mem_filter.mp hi).2⟩
    rw [← he'] at hm
    exact Finset.notMem_erase _ _ hm
  · intro a ha
    obtain ⟨i, hi, hlt, he⟩ := removeCorner_surj mu a (Finset.mem_filter.mp ha).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hi⟩, he⟩

theorem _root_.solution {d N : ℕ} (_hd : 0 < d) (hN : 0 < N) :
    (teleportMatrix d N).PosSemidef := by
  have hgram : columnGram d N = teleportMatrix d N := by
    ext mu nu
    change columnGram d N mu nu = teleportEntry mu.val nu.val
    by_cases h : mu = nu
    · subst nu
      exact gramEntry_eq_of_eq hN mu
    · exact gramEntry_eq_of_ne hN mu nu h
  rw [← hgram]
  simpa only [columnGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (incidence d N)

end QAlgorithms.Papers.Independent.Extend50.P27
end
