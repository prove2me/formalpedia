-- Prove2me | solution 1 for BlottoFPTAS.Main.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:22:48.746177+00:00
-- url     : https://prove2.me/submissions/a03ac1d9-3031-470c-98ba-79d1c9bfd014

import Mathlib
import Definitions.hex_24.hex_64.Def_BlottoFPTAS_Main_Learning

open BlottoFPTAS.Main

lemma blotto_eq14_inner {N : ℕ} [NeZero N] (l : Bool × Fin N → ℝ)
    (hl : (∀ sa, 0 ≤ l sa) ∧ ∑ sa, l sa = 1) (D : Fin N → ℝ) :
    ∑ sa : Bool × Fin N, l sa * sgn sa.1 * D sa.2 ≤ ⨆ a, |D a| := by
  have hb : BddAbove (Set.range fun a => |D a|) := Set.finite_range _ |>.bddAbove
  calc ∑ sa : Bool × Fin N, l sa * sgn sa.1 * D sa.2
      ≤ ∑ sa : Bool × Fin N, l sa * ⨆ a, |D a| := by
        apply Finset.sum_le_sum
        intro sa _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hl.1 sa)
        have h1 : sgn sa.1 * D sa.2 ≤ |D sa.2| := by
          unfold sgn
          split_ifs
          · simpa using le_abs_self (D sa.2)
          · simpa using neg_le_abs (D sa.2)
        exact h1.trans (le_ciSup hb sa.2)
    _ = ⨆ a, |D a| := by rw [← Finset.sum_mul, hl.2, one_mul]

lemma blotto_eq14_gen {m N : ℕ} (hN : 0 < N) (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (D : Fin m → Fin N → ℝ) :
    IsGreatest {u : ℝ | ∃ l : Fin m → Bool × Fin N → ℝ, IsMult l ∧ u = pair w l D}
      (∑ j, w j * ⨆ a : Fin N, |D j a|) := by
  have : NeZero N := ⟨by omega⟩
  constructor
  · have hmax : ∀ j, ∃ a, |D j a| = ⨆ a, |D j a| := fun j =>
      exists_eq_ciSup_of_finite
    choose a ha using hmax
    refine ⟨fun j sa => if sa = (decide (0 ≤ D j (a j)), a j) then 1 else 0, ?_, ?_⟩
    · intro j
      refine ⟨fun sa => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp
    · unfold pair
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [← ha j]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      unfold sgn
      by_cases h : 0 ≤ D j (a j)
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.mp h)]
  · rintro u ⟨l, hl, rfl⟩
    unfold pair
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (blotto_eq14_inner (l j) (hl j) (D j)) (hw j).le

theorem solution {m N : ℕ} (hN : 0 < N) (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (_hsum : ∑ j, w j = 1) (p : Fin m → Fin N → ℝ) (_hp : IsAux p) :
    (∀ x : Fin m → Fin N,
      IsGreatest
        {u : ℝ | ∃ l : Fin m → Bool × Fin N → ℝ, IsMult l ∧
          u = pair w l (fun j a => cdfAux p j a - cdfAlloc x j a)}
        (dW w (cdfAux p) (cdfAlloc x))) ∧
    (∀ π : (Fin m → Fin N) → ℝ, IsDist π →
      IsGreatest
        {u : ℝ | ∃ l : Fin m → Bool × Fin N → ℝ, IsMult l ∧
          u = pair w l (fun j a => cdfAux p j a - cdfDistr π j a)}
        (dW w (cdfAux p) (cdfDistr π))) :=
  ⟨fun _ => blotto_eq14_gen hN w hw _, fun _ _ => blotto_eq14_gen hN w hw _⟩
