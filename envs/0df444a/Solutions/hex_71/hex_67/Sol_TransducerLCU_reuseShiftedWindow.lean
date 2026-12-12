-- Prove2me | solution 1 for TransducerLCU.reuseShiftedWindow
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:46:27.336105+00:00
-- url     : https://prove2.me/submissions/4600a63c-d7f3-41b6-92e0-33424a45fd13

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse
import Theorems.hex_51.hex_ac.Thm_TransducerLCU_lemma_3_4

open Matrix TransducerLCU

theorem solution {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (R k : ℕ) (hR : 0 < R) :
    (((R + k : ℕ) : ℂ) / (R : ℂ)) • reuseP S (R + k) -
        ((k : ℂ) / (R : ℂ)) • reuseP S k =
      V - eBlock S * (tBlock S ^ k * reuseG (tBlock S) R) * Γ := by
  classical
  let T := tBlock S
  let E := eBlock S
  let Sums (n : ℕ) : Matrix κ κ ℂ := ∑ j ∈ Finset.range n, T ^ j
  have ha (n : ℕ) :
      (n : ℂ) • reuseP S n = (n : ℂ) • V - E * Sums n * Γ := by
    rcases n with _ | n
    · simp [Sums]
    · have hpos : 1 ≤ n + 1 := by omega
      have hn : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hErr : (↑(n + 1 : ℕ) : ℂ) • V -
          (↑(n + 1 : ℕ) : ℂ) • reuseP S (n+1) = E * Sums (n+1) * Γ := by
        rw [← smul_sub, lemma_3_4 S V Γ hS _ hpos]
        change (↑(n + 1 : ℕ) : ℂ) • (E * ((↑(n + 1 : ℕ) : ℂ)⁻¹ • Sums (n+1)) * Γ) =
          E * Sums (n+1) * Γ
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul]
      calc
        _ = (↑(n + 1 : ℕ) : ℂ) • V -
            ((↑(n + 1 : ℕ) : ℂ) • V - (↑(n + 1 : ℕ) : ℂ) • reuseP S (n+1)) :=
          (sub_sub_cancel _ _).symm
        _ = _ := by rw [hErr]
  have hsum : Sums (R + k) = Sums k + T ^ k * Sums R := by
    rw [Nat.add_comm R k]
    simp only [Sums, Finset.sum_range_add, Matrix.mul_sum, pow_add]
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  calc
    _ = ((R : ℂ)⁻¹) • ((↑(R + k : ℕ) : ℂ) • reuseP S (R + k) -
        (k : ℂ) • reuseP S k) := by
      rw [smul_sub, smul_smul, smul_smul]
      simp only [div_eq_mul_inv]
      rw [mul_comm (R : ℂ)⁻¹, mul_comm (R : ℂ)⁻¹]
    _ = ((R : ℂ)⁻¹) • ((R : ℂ) • V - E * (T ^ k * Sums R) * Γ) := by
      rw [ha (R + k), ha k, hsum, Matrix.mul_add, Matrix.add_mul]
      push_cast
      rw [add_smul]
      abel
    _ = _ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]
      change V - (R : ℂ)⁻¹ • (E * (T ^ k * Sums R) * Γ) =
        V - E * (T ^ k * ((R : ℂ)⁻¹ • Sums R)) * Γ
      simp only [Matrix.mul_smul, Matrix.smul_mul]
