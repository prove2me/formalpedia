-- Prove2me | solution 1 for OptLocalHamSim.eq_102_103
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:01:40.247854+00:00
-- url     : https://prove2.me/submissions/ede2ef50-766b-4beb-8548-944bb32b81bf

import Mathlib
import Definitions.hex_26.hex_11.Def_OptLocalHamSim_descProd
section
open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.Eq102

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem descProd_succ (X : ℕ → Matrix m m ℂ) (a k : ℕ) :
    descProd X a (k + 1) = X (a + k + 1) * descProd X a k := by
  unfold descProd
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp [Fin.val_castSucc, Fin.val_last]

theorem descProd_zero (X : ℕ → Matrix m m ℂ) (a : ℕ) : descProd X a 0 = 1 := by
  simp [descProd]

theorem descProd_mem (X : ℕ → Matrix m m ℂ) (a k : ℕ)
    (h : ∀ j, a < j → j ≤ a + k → X j ∈ Matrix.unitaryGroup m ℂ) :
    descProd X a k ∈ Matrix.unitaryGroup m ℂ := by
  induction k with
  | zero => rw [descProd_zero]; exact one_mem _
  | succ k ih =>
    rw [descProd_succ]
    exact mul_mem (h _ (by omega) (by omega)) (ih fun j h1 h2 => h j h1 (by omega))

theorem norm_unitary_mul_le (W : Matrix m m ℂ) (hW : W ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix m n ℂ) : ‖W * X‖ ≤ ‖X‖ := by
  have : ‖W‖ ≤ 1 := by
    rcases isEmpty_or_nonempty m with h | h
    · simp [Subsingleton.elim W 0]
    · exact (CStarRing.norm_of_mem_unitary hW).le
  calc ‖W * X‖ ≤ ‖W‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖X‖ := by gcongr
    _ = ‖X‖ := one_mul _

theorem norm_mul_unitary_le (W : Matrix n n ℂ) (hW : W ∈ Matrix.unitaryGroup n ℂ)
    (X : Matrix m n ℂ) : ‖X * W‖ ≤ ‖X‖ := by
  have : ‖W‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with h | h
    · simp [Subsingleton.elim W 0]
    · exact (CStarRing.norm_of_mem_unitary hW).le
  calc ‖X * W‖ ≤ ‖X‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := mul_one _

theorem tele (V : ℕ → Matrix m m ℂ) (U : ℕ → Matrix n n ℂ) (ι : Matrix m n ℂ) (s : ℕ) :
    descProd V 0 s * ι - ι * descProd U 0 s =
        ∑ j ∈ Finset.Icc 1 s, descProd V j (s - j) * (V j * ι - ι * U j) * descProd U 0 (j - 1) := by
  induction s with
  | zero => simp [descProd_zero]
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : ∀ j ∈ Finset.Icc 1 s, descProd V j (s + 1 - j) = V (s + 1) * descProd V j (s - j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have : s + 1 - j = (s - j) + 1 := by omega
      rw [this, descProd_succ]
      congr 3; omega
    rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
    have h2 : ∑ j ∈ Finset.Icc 1 s, V (s + 1) * descProd V j (s - j) * (V j * ι - ι * U j) * descProd U 0 (j - 1)
        = V (s + 1) * ∑ j ∈ Finset.Icc 1 s, descProd V j (s - j) * (V j * ι - ι * U j) * descProd U 0 (j - 1) := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sum]
    rw [h2, ← ih, descProd_succ, descProd_succ U 0 s]
    simp only [Nat.sub_self, descProd_zero, zero_add, Nat.add_sub_cancel, mul_one, one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
    abel

end OptLocalHamSim.Dev.Eq102

namespace OptLocalHamSim

theorem chk_eq_102_103 {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : ℕ → Matrix m m ℂ) (U : ℕ → Matrix n n ℂ) (ι : Matrix m n ℂ) (s : ℕ) :
    descProd V 0 s * ι - ι * descProd U 0 s =
        ∑ j ∈ Finset.Icc 1 s, descProd V j (s - j) * (V j * ι - ι * U j) * descProd U 0 (j - 1) ∧
      ((∀ j ∈ Finset.Icc 1 s, V j ∈ Matrix.unitaryGroup m ℂ ∧ U j ∈ Matrix.unitaryGroup n ℂ) →
        ∀ η : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 s, ‖V j * ι - ι * U j‖ ≤ η j) →
          ‖descProd V 0 s * ι - ι * descProd U 0 s‖ ≤
              ∑ j ∈ Finset.Icc 1 s, ‖V j * ι - ι * U j‖ ∧
            ∑ j ∈ Finset.Icc 1 s, ‖V j * ι - ι * U j‖ ≤ ∑ j ∈ Finset.Icc 1 s, η j) := by
  refine ⟨Dev.Eq102.tele V U ι s, fun hu η hη => ⟨?_, Finset.sum_le_sum hη⟩⟩
  rw [Dev.Eq102.tele]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have hV : descProd V j (s - j) ∈ Matrix.unitaryGroup m ℂ :=
    Dev.Eq102.descProd_mem V j (s - j) fun i h1 h2 =>
      (hu i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
  have hU : descProd U 0 (j - 1) ∈ Matrix.unitaryGroup n ℂ :=
    Dev.Eq102.descProd_mem U 0 (j - 1) fun i h1 h2 =>
      (hu i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2
  exact (Dev.Eq102.norm_mul_unitary_le _ hU _).trans (Dev.Eq102.norm_unitary_mul_le _ hV _)

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_eq_102_103 := @OptLocalHamSim.chk_eq_102_103
