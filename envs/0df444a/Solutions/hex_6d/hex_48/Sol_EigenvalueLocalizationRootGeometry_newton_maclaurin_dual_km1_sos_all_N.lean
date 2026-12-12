-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.newton_maclaurin_dual_km1_sos_all_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:10:52.65239+00:00
-- url     : https://prove2.me/submissions/1bbed9a4-f1e6-40ac-a8a2-77636fcad16f

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_14.hex_75.Thm_EigenvalueLocalizationRootGeometry_newton_maclaurin_k1_sos_all_N
import Theorems.hex_2e.hex_f8.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_mul_except2
import Theorems.hex_41.hex_a8.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_mul_except2
import Theorems.hex_d4.hex_17.Thm_EigenvalueLocalizationRootGeometry_prodExcept_symm_mul_except2
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr
import Theorems.hex_a5.hex_c8.Thm_EigenvalueLocalizationRootGeometry_sum1_mul_left
import Theorems.hex_d1.hex_d1.Thm_EigenvalueLocalizationRootGeometry_sumPairs_nonneg

open EigenvalueLocalizationRootGeometry

theorem solution (r : Nat → Int) (N : Nat) :
    let eNm1 := sum1 (fun i => prodExcept r i N) N;
    let eNm2 := sumPairs (fun i j => prodExcept2 r i j N) N;
    let eN := prod1 r N;
    ((N : Int) - 1) * eNm1 ^ 2 - 2 * (N : Int) * eNm2 * eN
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N ∧
    2 * (N : Int) * eNm2 * eN ≤ ((N : Int) - 1) * eNm1 ^ 2 := by
  dsimp only
  let y : Nat → Int := fun i => prodExcept r i N
  have hk1 := (newton_maclaurin_k1_sos_all_N y N).1
  have hpair_prod : sumPairs (fun i j => y i * y j) N
      = sumPairs (fun i j => prodExcept2 r i j N) N * prod1 r N := by
    have hgen : ∀ m : Nat, m ≤ N →
        sumPairs (fun i j => y i * y j) m
          = sumPairs (fun i j => prodExcept2 r i j N) m * prod1 r N := by
      intro m hm
      induction m with
      | zero => simp [sumPairs]
      | succ k ihk =>
        rw [sumPairs, sumPairs, ihk (by omega)]
        have hline : sum1 (fun i => y i * y (k + 1)) k
            = sum1 (fun i => prodExcept2 r i (k + 1) N) k * prod1 r N := by
          have hmul : sum1 (fun i => prodExcept2 r i (k + 1) N) k * prod1 r N
              = sum1 (fun i => prod1 r N * prodExcept2 r i (k + 1) N) k := by
            rw [← sum1_mul_left]; grind
          rw [hmul]
          exact sum1_congr k (fun i hi1 hik => by
            simp only [y]
            have h1 := prodExcept_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have h2 := prodExcept_symm_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have hp1 := prod1_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            rw [h1, h2, hp1]; grind)
        rw [hline]; grind
    exact hgen N (Nat.le_refl N)
  have hpair_diff : sumPairs (fun i j => (y i - y j) ^ 2) N
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N := by
    have hgen : ∀ m : Nat, m ≤ N →
        sumPairs (fun i j => (y i - y j) ^ 2) m
          = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ k ihk =>
        rw [sumPairs, sumPairs, ihk (by omega)]
        have hline : sum1 (fun i => (y i - y (k + 1)) ^ 2) k
            = sum1 (fun i => prodExcept2 r i (k + 1) N ^ 2 * (r i - r (k + 1)) ^ 2) k :=
          sum1_congr k (fun i hi1 hik => by
            simp only [y]
            have h1 := prodExcept_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have h2 := prodExcept_symm_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            rw [h1, h2]; grind)
        rw [hline]
    exact hgen N (Nat.le_refl N)
  have hid : ((N : Int) - 1) * sum1 (fun i => prodExcept r i N) N ^ 2
      - 2 * (N : Int) * sumPairs (fun i j => prodExcept2 r i j N) N * prod1 r N
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N := by
    simp only [y] at hk1 hpair_prod hpair_diff
    grind
  have hnn : 0 ≤ sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N :=
    sumPairs_nonneg N (fun _ _ _ _ _ => Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _))
  exact ⟨hid, by omega⟩
