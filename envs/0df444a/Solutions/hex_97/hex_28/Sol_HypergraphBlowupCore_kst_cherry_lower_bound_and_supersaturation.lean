-- Prove2me | solution 1 for HypergraphBlowupCore.kst_cherry_lower_bound_and_supersaturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:15:55.318969+00:00
-- url     : https://prove2.me/submissions/52e4a4e7-a228-4c41-a69c-bc6d800c0c2f

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM
import Theorems.hex_25.hex_25.Thm_HypergraphBlowupCore_jensen_square_any_n
import Theorems.hex_f1.hex_93.Thm_HypergraphBlowupCore_sumInt_congr
import Theorems.hex_e7.hex_11.Thm_HypergraphBlowupCore_sumInt_nonneg
import Theorems.hex_9a.hex_41.Thm_HypergraphBlowupCore_sumInt_sub
import Theorems.hex_31.hex_f0.Thm_HypergraphBlowupCore_sumNat_to_sumInt

open HypergraphBlowupCore

theorem solution (n : Nat) (d : Fin n → Nat) :
    let E : Int := (sumNat n d : Int)
    let cherries : Int := sumInt n (fun i => (d i : Int) * ((d i : Int) - 1))
    ((n : Int) * cherries ≥ E * (E - (n : Int))) ∧
    (∀ t : Nat, E ≥ (n : Int) * (t : Int) →
      cherries ≥ (n : Int) * (t : Int) * ((t : Int) - 1)) := by
  dsimp only
  have hE : (sumNat n d : Int) = sumInt n (fun i => (d i : Int)) := sumNat_to_sumInt n d
  have hch : sumInt n (fun i => (d i : Int) * ((d i : Int) - 1)) =
             sumInt n (fun i => (d i : Int) * (d i : Int)) - sumInt n (fun i => (d i : Int)) := by
    rw [← sumInt_sub]
    apply sumInt_congr; intro i; grind
  have hj := jensen_square_any_n n (fun i => (d i : Int))
  have hpart1 : (n : Int) * sumInt n (fun i => (d i : Int) * ((d i : Int) - 1)) ≥
                (sumNat n d : Int) * ((sumNat n d : Int) - (n : Int)) := by
    rw [hE, hch]
    grind
  refine ⟨hpart1, ?_⟩
  intro t hEt
  by_cases hn0 : n = 0
  · subst hn0
    simp [sumInt]
  · have hn_pos : (0 : Int) < (n : Int) := by omega
    by_cases ht0 : t = 0
    · subst ht0
      have hnn : 0 ≤ sumInt n (fun i => (d i : Int) * ((d i : Int) - 1)) := by
        apply sumInt_nonneg; intro i
        have hdi : (0 : Int) ≤ (d i : Int) := Int.natCast_nonneg _
        by_cases h0 : d i = 0
        · rw [h0]; omega
        · have : (1 : Int) ≤ (d i : Int) := by omega
          exact Int.mul_nonneg hdi (by omega)
      have hrhs : (n : Int) * (0 : Int) * ((0 : Int) - 1) = 0 := by omega
      omega
    · have ht1 : (1 : Int) ≤ (t : Int) := by omega
      have hdiff1 : (0 : Int) ≤ (sumNat n d : Int) - (n : Int) * (t : Int) := by omega
      have hnt_nn : (0 : Int) ≤ (n : Int) * (t : Int) := Int.mul_nonneg (Int.le_of_lt hn_pos) (by omega)
      have hmono :
          (n : Int) * (t : Int) * ((n : Int) * (t : Int) - (n : Int)) ≤
          (sumNat n d : Int) * ((sumNat n d : Int) - (n : Int)) := by
        have hident :
            (sumNat n d : Int) * ((sumNat n d : Int) - (n : Int)) -
            (n : Int) * (t : Int) * ((n : Int) * (t : Int) - (n : Int)) =
            ((sumNat n d : Int) - (n : Int) * (t : Int)) *
            (((sumNat n d : Int) - (n : Int) * (t : Int)) +
             (n : Int) * (2 * (t : Int) - 1)) := by grind
        have hfac2 : 0 ≤ ((sumNat n d : Int) - (n : Int) * (t : Int)) + (n : Int) * (2 * (t : Int) - 1) := by
          have : 0 ≤ (n : Int) * (2 * (t : Int) - 1) :=
            Int.mul_nonneg (Int.le_of_lt hn_pos) (by omega)
          omega
        have hprod := Int.mul_nonneg hdiff1 hfac2
        omega
      have hcomb :
          (n : Int) * ((n : Int) * (t : Int) * ((t : Int) - 1)) ≤
          (n : Int) * sumInt n (fun i => (d i : Int) * ((d i : Int) - 1)) := by
        have hrew : (n : Int) * ((n : Int) * (t : Int) * ((t : Int) - 1)) =
                    (n : Int) * (t : Int) * ((n : Int) * (t : Int) - (n : Int)) := by grind
        omega
      exact Int.le_of_mul_le_mul_left hcomb hn_pos
