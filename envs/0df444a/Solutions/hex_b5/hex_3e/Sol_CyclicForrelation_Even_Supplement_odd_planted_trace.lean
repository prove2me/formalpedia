-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.odd_planted_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:39:50.398871+00:00
-- url     : https://prove2.me/submissions/6679aa88-7dac-4c88-a8e8-a2f8c34db6d2

import Theorems.hex_27.hex_f3.Thm_CyclicForrelation_Even_planted_operator_identity
import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

namespace CyclicForrelation.Even.Supplement.Aux_OPT

theorem phase_mul_self {n : ℕ} (f : Cube n → Bool) :
    phaseOracle f * phaseOracle f = (1 : Matrix (Cube n) (Cube n) ℝ) := by
  unfold phaseOracle
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x
  unfold signValue; split_ifs <;> norm_num

theorem phase_comm {n : ℕ} (f g : Cube n → Bool) :
    phaseOracle f * phaseOracle g = (phaseOracle g * phaseOracle f : Matrix (Cube n) (Cube n) ℝ) := by
  unfold phaseOracle
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem phase_xor {n : ℕ} (f g : Cube n → Bool) :
    phaseOracle (fun x => Bool.xor (f x) (g x)) =
      (phaseOracle f * phaseOracle g : Matrix (Cube n) (Cube n) ℝ) := by
  unfold phaseOracle
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  unfold signValue; cases hf : f x <;> cases hg : g x <;> simp [hf, hg]

theorem prod_ofFn_peel {M : Type} [Monoid M] (r : ℕ) (φ : Fin (r + 2) → M) :
    (List.ofFn φ).prod =
      φ 0 * (List.ofFn (fun i : Fin r => φ i.succ.castSucc)).prod * φ (Fin.last _) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    List.ofFn_succ, List.prod_cons, Fin.castSucc_zero, mul_assoc]

theorem trace_diag_mul {n : ℕ} (B : Cube n → Bool) (M : Matrix (Cube n) (Cube n) ℝ) :
    Matrix.trace (phaseOracle B * M) = ∑ y, signValue (B y) * M y y := by
  unfold phaseOracle Matrix.trace
  simp [Matrix.diagonal_mul]

theorem odd_op {n k : ℕ} (hk : 2 ≤ k) (g : OracleTuple n k)
    (DB : Matrix (Cube n) (Cube n) ℝ)
    (hW : cyclicOperator g = hadamard n * DB * hadamard n) :
    cyclicOperator (oddLift g) =
      phaseOracle (quadraticBit (n := n)) * hadamard n * DB * phaseOracle (quadraticBit (n := n)) *
        hadamard n * phaseOracle (capLast n) * hadamard n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  set H := hadamard n with hH
  set P := phaseOracle (quadraticBit (n := n)) with hP
  set Lp := phaseOracle (capLast n) with hLp
  have hHH : H * H = 1 := hadamard_mul_self n
  set F : Fin (k' + 2) → Matrix (Cube n) (Cube n) ℝ := fun j => phaseOracle (g j) * H with hF
  set Mid := (List.ofFn (fun i : Fin k' => F i.succ.castSucc)).prod with hMid
  set D := phaseOracle (g (Fin.last _)) with hD
  have hW' : F 0 * Mid * F (Fin.last _) = H * DB * H := by
    rw [← hW]; unfold cyclicOperator; rw [← List.ofFn_eq_map, prod_ofFn_peel]
  have hodd : cyclicOperator (oddLift g) = (P * F 0) * Mid * (P * F (Fin.last _)) * (Lp * H) := by
    unfold cyclicOperator
    rw [← List.ofFn_eq_map, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton, prod_ofFn_peel]
    have hlast : oddLift g (Fin.last _) = capLast n := by
      funext x; simp [oddLift]
    have h0 : oddLift g (Fin.castSucc 0) = fun x => Bool.xor (quadraticBit x) (g 0 x) := by
      funext x; simp [oddLift]
    have hl : oddLift g (Fin.castSucc (Fin.last (k' + 1))) =
        fun x => Bool.xor (quadraticBit x) (g (Fin.last _) x) := by
      funext x; simp only [oddLift]
      rw [dif_pos (by simp), if_pos (by simp)]; rfl
    have hm : ∀ i : Fin k', oddLift g (Fin.castSucc i.succ.castSucc) = g i.succ.castSucc := by
      intro i; funext x; simp only [oddLift]
      rw [dif_pos (by first | omega | (simp; omega) | simp), if_neg (by first | omega | (simp; omega) | simp)]
      rfl
    rw [hlast, h0, hl]
    simp only [hm]
    rw [phase_xor, phase_xor]
    simp only [hP, hLp, hH, hMid, hF, Matrix.mul_assoc]
  -- F0 * Mid = H * DB * D
  have hFM : F 0 * Mid = H * DB * D := by
    have h1 : F (Fin.last _) * (H * D) = 1 := by
      rw [hF]; dsimp only
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc H H, hHH, Matrix.one_mul, ← hD, phase_mul_self]
    calc F 0 * Mid = F 0 * Mid * (F (Fin.last _) * (H * D)) := by rw [h1, Matrix.mul_one]
      _ = (F 0 * Mid * F (Fin.last _)) * (H * D) := by simp only [Matrix.mul_assoc]
      _ = H * DB * D := by
        rw [hW']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc H H, hHH, Matrix.one_mul]
  rw [hodd]
  have e1 : P * F 0 * Mid * (P * F (Fin.last _)) * (Lp * H) =
      P * (F 0 * Mid) * P * (D * H) * (Lp * H) := by
    rw [show F (Fin.last _) = D * H from rfl]
    simp only [Matrix.mul_assoc]
  rw [e1, hFM]
  have hDP : D * P * D = P := by
    rw [hD, hP, phase_comm, Matrix.mul_assoc, phase_mul_self, Matrix.mul_one]
  calc P * (H * DB * D) * P * (D * H) * (Lp * H)
      = P * H * DB * (D * P * D) * H * Lp * H := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hDP]

end CyclicForrelation.Even.Supplement.Aux_OPT

open CyclicForrelation.Even.Supplement.Aux_OPT

theorem solution (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicTrace (oddPlantedTuple t A B) =
      (∑ y, capWeight n y * signValue (B y)) / (cubeSize n : ℝ) := by
  have hop := odd_op (by omega : 2 ≤ 2 * m) (plantedTuple t A B) (phaseOracle B)
    (planted_operator_identity n m hm t A B)
  unfold cyclicTrace oddPlantedTuple
  rw [hop]
  congr 1
  set P := phaseOracle (quadraticBit (n := n))
  set H := hadamard n
  set Lp := phaseOracle (capLast n)
  rw [show P * H * phaseOracle B * P * H * Lp * H = (P * H) * (phaseOracle B * P * H * Lp * H) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
    show phaseOracle B * P * H * Lp * H * (P * H) = phaseOracle B * (P * H * Lp * H * P * H) by
      simp only [Matrix.mul_assoc], trace_diag_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [mul_comm]; rfl
