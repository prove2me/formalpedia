-- Prove2me | solution 1 for N4Code.alpha3_closed_count1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:43.675777+00:00
-- url     : https://prove2.me/submissions/2c4ce069-fa06-4971-ad16-923a9e503a34

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_c5.hex_cf.Thm_N4Code_Y3_iff_col1
import Theorems.hex_16.hex_11.Thm_N4Code_dCode_eq_dRow2_of_Y3_col1
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_97.hex_9d.Thm_N4Code_goodWords_card_1356
import Theorems.hex_7d.hex_e6.Thm_N4Code_goodWord_iff_1356
import Theorems.hex_ec.hex_43.Thm_N4Code_Y3_iff_weights_count1
import Theorems.hex_32.hex_98.Thm_N4Code_w_i_eq_of_single
import Theorems.hex_09.hex_02.Thm_N4Code_w_i_eq_zero_of_single_false
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    alpha3 C t d =
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
                dRow2WeightEq C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  unfold alpha3
  let F : ℕ × ℕ × ℕ → Finset (Word n) := fun w => GoodWords C
    (fun i => if i = 1 then 1 else if i = 3 then w.1 else if i = 5 then w.2.1 else
      if i = 6 then w.2.2 else 0)
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 0 (count C 3)) ×ˢ ((Finset.Icc 0 (count C 5)) ×ˢ (Finset.Icc 0 (count C 6)))
  let W : Finset (ℕ × ℕ × ℕ) := S.filter
    (fun w => (Y3WeightCondA C w.1 w.2.1 w.2.2 ∨ Y3WeightCondB C w.1 w.2.1 w.2.2) ∧
      dRow2WeightEq C w.1 w.2.1 w.2.2 d)
  have hA : (Finset.univ.filter fun y : Word n => Y3 C t y ∧ dCode C y = d) = W.biUnion F := by
    ext y
    constructor
    · intro hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hy3, hd⟩
      let w3 := w_i C 3 y
      let w5 := w_i C 5 y
      let w6 := w_i C 6 y
      have hyt : y t = true := (Y3_iff_col1 C t y hcol).1 hy3 |>.1
      have hw1 : w_i C 1 y = 1 := w_i_eq_of_single C 1 t y h1 (by rw [hcol]; decide) hyt
      have hw3le : w3 ≤ count C 3 := w_i_le_count C 3 y
      have hw5le : w5 ≤ count C 5 := w_i_le_count C 5 y
      have hw6le : w6 ≤ count C 6 := w_i_le_count C 6 y
      have hcond : Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6 := by
        rcases (Y3_iff_weights_count1 C t y htypes h1 hcol).1 hy3 with ⟨_hyt, hcases⟩
        rcases hcases with hA | hB
        · left; exact hA
        · right; exact hB
      have hdrow : dRow2WeightEq C w3 w5 w6 d := by
        have hdCode : dCode C y = d := hd
        have hdrow2 := dCode_eq_dRow2_of_Y3_col1 C t y hcol hy3
        have hdr2 := dRow2_of_type1356 C htypes y
        rw [hdrow2] at hdCode
        rw [hdr2] at hdCode
        rw [hw1] at hdCode
        exact hdCode
      refine Finset.mem_biUnion.mpr ⟨(w3, (w5, w6)), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le w3, hw3le⟩, ?_⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le w5, hw5le⟩,
            Finset.mem_Icc.mpr ⟨Nat.zero_le w6, hw6le⟩⟩
        · exact ⟨hcond, hdrow⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        have hgood : y ∈ GoodWords C (fun i => if i = 1 then 1 else if i = 3 then w3 else
          if i = 5 then w5 else if i = 6 then w6 else 0) :=
          (goodWord_iff_1356 C htypes w3 w5 w6 y).2 ⟨hw1, rfl, rfl, rfl⟩
        exact (Finset.mem_filter.mp hgood).2
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨hcond, hdrow⟩
      have hygood := (goodWord_iff_1356 C htypes w.1 w.2.1 w.2.2 y).1 hyw
      rcases hygood with ⟨hw1, hw3, hw5, hw6⟩
      have hyt : y t = true := by
        by_contra hf
        have hf' : y t = false := by
          by_cases hb : y t = true
          · exact False.elim (hf hb)
          · exact Bool.eq_false_of_not_eq_true hb
        have hw0 := w_i_eq_zero_of_single_false C 1 t y h1 (by rw [hcol]; decide) hf'
        omega
      have hcond' : Y3WeightCondA C (w_i C 3 y) (w_i C 5 y) (w_i C 6 y) ∨
          Y3WeightCondB C (w_i C 3 y) (w_i C 5 y) (w_i C 6 y) := by
        rcases hcond with hA | hB
        · left; simpa [← hw3, ← hw5, ← hw6] using hA
        · right; simpa [← hw3, ← hw5, ← hw6] using hB
      have hy3 : Y3 C t y := (Y3_iff_weights_count1 C t y htypes h1 hcol).2 ⟨hyt, hcond'⟩
      have hd : dCode C y = d := by
        have hdrow2 := dCode_eq_dRow2_of_Y3_col1 C t y hcol hy3
        have hdr2 := dRow2_of_type1356 C htypes y
        rw [hdrow2, hdr2]
        rw [hw1]
        rw [hw3, hw5, hw6]
        exact hdrow
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hy3, hd⟩⟩
  rw [hA]
  have hdisj : ((W : Set (ℕ × ℕ × ℕ))).PairwiseDisjoint F := by
    intro a ha b hb hab
    change Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have ha' := (goodWord_iff_1356 C htypes a.1 a.2.1 a.2.2 y).1 hya
    have hb' := (goodWord_iff_1356 C htypes b.1 b.2.1 b.2.2 y).1 hyb
    have h3 : w_i C 3 y = a.1 := ha'.2.1
    have h3' : w_i C 3 y = b.1 := hb'.2.1
    have hab1 : a.1 = b.1 := h3.symm.trans h3'
    have h5 : w_i C 5 y = a.2.1 := ha'.2.2.1
    have h5' : w_i C 5 y = b.2.1 := hb'.2.2.1
    have hab2 : a.2.1 = b.2.1 := h5.symm.trans h5'
    have h6 : w_i C 6 y = a.2.2 := ha'.2.2.2
    have h6' : w_i C 6 y = b.2.2 := hb'.2.2.2
    have hab3 : a.2.2 = b.2.2 := h6.symm.trans h6'
    exact hab (Prod.ext hab1 (Prod.ext hab2 hab3))
  rw [Finset.card_biUnion hdisj]
  simp [W, S, F, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro w3 hw3
  apply Finset.sum_congr rfl
  intro w5 hw5
  apply Finset.sum_congr rfl
  intro w6 hw6
  by_cases hcond : (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
      dRow2WeightEq C w3 w5 w6 d
  · rw [if_pos hcond, if_pos hcond]
    rw [goodWords_card_1356 C htypes h1 w3 w5 w6]
  · rw [if_neg hcond, if_neg hcond]
end N4Code
