-- Prove2me | solution 1 for SmallSecretLWE.Classical.corollary_4_8
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:46:02.681981+00:00
-- url     : https://prove2.me/submissions/823a31b8-ec9c-4007-8039-866d9e9820e0

import Mathlib
import Definitions.hex_61.hex_43.Def_PrefixMixLearn_Proper_Machine
import Definitions.hex_1a.hex_96.Def_SmallSecretLWE_Classical_Basic
import Definitions.hex_b6.hex_ea.Def_SmallSecretLWE_Classical_Encoding

open PrefixMixLearn.Proper (Program HaltsWithin outProb)
open PrefixMixLearn.Proper

open SmallSecretLWE.Classical

/-- If the output event is unsatisfiable, the probability of outputting it is `0`. -/
lemma outProb_of_false (P : Program) (O : Oracle) (input : List ℕ) (E : List ℕ → Prop)
    (hE : ∀ o, ¬ E o) : outProb P O input E = 0 := by
  have hset : {s : MState | ∃ o, s.out = some o ∧ E o} = ∅ := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨o, -, ho⟩
    exact hE o ho
  simp [outProb, hset]

/-- With `m = 0` the required output `c ∈ Z_q^m` cannot have a coordinate equal to `±1`, so the
asserted success probability `1 - 2δ > 0` is unattainable. -/
theorem solution : ¬ (∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
    ∃ (P : Program) (K : ℝ) (c : ℕ), 0 < K ∧
      ∀ (k n l q m : ℕ) [NeZero q], 0 < k → 0 < n → 0 < l →
      ∀ (R δ : ℝ), 0 ≤ R → 0 < δ → δ < 1 / 2 →
      ∀ A : Matrix (Fin m) (Fin n) (ZMod q), HasKSparseRows k A →
      ∀ f : ℝ,
        (((k + 1) / 2 ≤ l ∧ l + k / 2 ≤ n ∧
            1 / α * ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l))) *
              ((q : ℝ) - 1) ^ (k / 2) * (C * n / l) ^ ((k + 1) / 2) ≤ (m : ℝ) ∧
            f = ((q : ℝ) - 1) ^ (k / 2) * (C * n / l) ^ ((k + 1) / 2) *
              Real.sqrt ((n.choose l : ℝ) * ((q : ℝ) - 1) ^ l /
                ((⌊R / 4⌋₊ + l).choose l : ℝ))) ∨
         (k ≤ l ∧ l ≤ n ∧
            1 / α * ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l))) * (C * n / l) ^ k ≤
              (m : ℝ) ∧
            f = (C * n / l) ^ k *
              Real.sqrt ((n.choose l : ℝ) * ((q : ℝ) - 1) ^ l /
                ((⌊R / 4⌋₊ + l).choose l : ℝ)))) →
        HaltsWithin P (paramOracle [R, δ]) (matrixInput k l A)
            (K * f * Real.log (2 + f + q + n + m + 1 / δ) ^ c) ∧
          1 - 2 * δ ≤ outProb P (paramOracle [R, δ]) (matrixInput k l A) (fun o =>
            ∃ cv : Fin m → ZMod q, o = vecCells cv ∧
              l1 cv ≤ 4 / Real.log (1 / α) *
                ((l : ℝ) * Real.log ((q : ℝ) * n / (R / 4 + l)) + Real.log (1 / δ) +
                  Real.log (Real.log (1 / δ)) + 12) ∧
              (∃ i, cv i = 1 ∨ cv i = -1) ∧
              l1 (A.transpose.mulVec cv) ≤ R)) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨P, K, c, hK, h⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have hm : 1 / (1 / 2 : ℝ) *
      ((((1 : ℕ)) : ℝ) * Real.log ((((2 : ℕ)) : ℝ) * ((1 : ℕ) : ℝ) /
        ((4 : ℝ) / 4 + ((1 : ℕ) : ℝ)))) * (C * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) ≤
      (((0 : ℕ)) : ℝ) := by
    norm_num
  have key := (h 1 1 1 2 0 one_pos one_pos one_pos 4 (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) 0 (fun i => i.elim0) _ (Or.inr ⟨le_refl 1, le_refl 1, hm, rfl⟩)).2
  rw [outProb_of_false] at key
  · norm_num at key
  · rintro o ⟨cv, -, -, ⟨i, -⟩, -⟩
    exact i.elim0
