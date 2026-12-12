-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.johnson_low_r_higher_rank_all_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:21:32.40468+00:00
-- url     : https://prove2.me/submissions/be1ee51a-948e-4fa1-8830-0df51e20674c

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_0b.hex_e7.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_pos_of_strictPosBool
import Theorems.hex_57.hex_11.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_factNat_pos
import Theorems.hex_97.hex_6a.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_johnsonEven_eval_eq
import Theorems.hex_ca.hex_ad.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_johnsonOdd_eval_eq
import Theorems.hex_c3.hex_c0.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_pos_of_pos_mul_pos

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution :
    ((johnsonEvenDiffPoly 3).length = 8 ∧ (johnsonEvenDiffPoly 4).length = 10 ∧
     (johnsonEvenDiffPoly 5).length = 12 ∧ (johnsonEvenDiffPoly 6).length = 14 ∧
     (johnsonOddDiffPoly 3 2).length = 8 ∧ (johnsonOddDiffPoly 4 3).length = 10 ∧
     (johnsonOddDiffPoly 5 4).length = 12 ∧ (johnsonOddDiffPoly 6 5).length = 14) ∧
    (∀ r ∈ ([3, 4, 5, 6] : List Nat), ∀ t : Nat,
      let pe := r + t
      let me := 2 * pe
      ((binomNat me r : Int) * (binomNat me r : Int) * (((pe : Int) + 1) * (4 * (pe : Int) - 1)) <
        ((binomNat (pe - 1) r : Int) * ((pe : Int) * (pe : Int)) +
         (binomNat pe r : Int) * (((pe : Int) + 1) * (3 * (pe : Int) - 1)) +
         (binomNat me r : Int) * (pe : Int)) * (binomNat (2 * me) r : Int)) ∧
      let po := (r - 1) + t
      let mo := 2 * po + 1
      (2 * ((binomNat mo r : Int) * (binomNat mo r : Int) * (((po : Int) + 1) * (4 * (po : Int) + 1))) <
        ((binomNat po r : Int) * ((2 * (po : Int) + 1) * (3 * (po : Int) + 1)) +
         (binomNat (po + 1) r : Int) * (((po : Int) + 1) * (2 * (po : Int) + 1)) +
         (binomNat mo r : Int) * (2 * (po : Int))) * (binomNat (2 * mo) r : Int))) := by
  have hdeg : (johnsonEvenDiffPoly 3).length = 8 ∧ (johnsonEvenDiffPoly 4).length = 10 ∧
      (johnsonEvenDiffPoly 5).length = 12 ∧ (johnsonEvenDiffPoly 6).length = 14 ∧
      (johnsonOddDiffPoly 3 2).length = 8 ∧ (johnsonOddDiffPoly 4 3).length = 10 ∧
      (johnsonOddDiffPoly 5 4).length = 12 ∧ (johnsonOddDiffPoly 6 5).length = 14 := by decide
  have hpe3 : polyStrictPosBool (johnsonEvenDiffPoly 3) = true := by decide
  have hpe4 : polyStrictPosBool (johnsonEvenDiffPoly 4) = true := by decide
  have hpe5 : polyStrictPosBool (johnsonEvenDiffPoly 5) = true := by decide
  have hpe6 : polyStrictPosBool (johnsonEvenDiffPoly 6) = true := by decide
  have hpo3 : polyStrictPosBool (johnsonOddDiffPoly 3 2) = true := by decide
  have hpo4 : polyStrictPosBool (johnsonOddDiffPoly 4 3) = true := by decide
  have hpo5 : polyStrictPosBool (johnsonOddDiffPoly 5 4) = true := by decide
  have hpo6 : polyStrictPosBool (johnsonOddDiffPoly 6 5) = true := by decide
  refine ⟨hdeg, ?_⟩
  intro r hr t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpe3 t
      rw [johnsonEven_eval_eq 3 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 3) (factNat_pos 3)) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpo3 t
      rw [johnsonOdd_eval_eq 3 2 t] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 3) (factNat_pos 3)) hp
      have hsub : (3 : Nat) - 1 = 2 := rfl
      dsimp only at hd ⊢; rw [hsub]; omega
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpe4 t
      rw [johnsonEven_eval_eq 4 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 4) (factNat_pos 4)) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpo4 t
      rw [johnsonOdd_eval_eq 4 3 t] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 4) (factNat_pos 4)) hp
      have hsub : (4 : Nat) - 1 = 3 := rfl
      dsimp only at hd ⊢; rw [hsub]; omega
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpe5 t
      rw [johnsonEven_eval_eq 5 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 5) (factNat_pos 5)) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpo5 t
      rw [johnsonOdd_eval_eq 5 4 t] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 5) (factNat_pos 5)) hp
      have hsub : (5 : Nat) - 1 = 4 := rfl
      dsimp only at hd ⊢; rw [hsub]; omega
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpe6 t
      rw [johnsonEven_eval_eq 6 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 6) (factNat_pos 6)) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpo6 t
      rw [johnsonOdd_eval_eq 6 5 t] at hp
      have hd := pos_of_pos_mul_pos (Int.mul_pos (factNat_pos 6) (factNat_pos 6)) hp
      have hsub : (6 : Nat) - 1 = 5 := rfl
      dsimp only at hd ⊢; rw [hsub]; omega
