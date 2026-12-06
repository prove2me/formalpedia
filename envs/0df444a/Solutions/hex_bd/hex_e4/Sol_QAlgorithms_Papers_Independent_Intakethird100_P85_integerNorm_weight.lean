-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.integerNorm_weight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:06:08.970911+00:00
-- url     : https://prove2.me/submissions/3df3f861-91f1-4976-a890-9908d3894f71

import Theorems.hex_9a.hex_28.Thm_QAlgorithms_Papers_Independent_Intakethird100_P85_conjugation_norm_formulas
import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Lemma 1, PDF p.2: squared weight equals an integer squared norm.
Vectors are presented in their unique dyadic omega-power coordinates. -/
theorem _root_.solution (d : ℕ) (a : Fin d → DyadicCoordinates)
    (integerNorm : ∃ m : ℤ, vectorNormSq (fun i => dyadicValue (a i).val) = (m : ℝ)) :
    (∑ i, coordinateWeight (a i).val) = vectorNormSq (fun i => dyadicValue (a i).val) := by
  classical
  have rational : ∀ (i : Fin d) (j : Fin 4), ∃ q : ℚ, (q : ℝ) = (a i).val j := by
    intro i j
    obtain ⟨m,k,hm⟩ := (a i).property j
    refine ⟨(m : ℚ) / 2^k, ?_⟩
    push_cast
    exact hm.symm
  choose q hq using rational
  let S : ℚ := ∑ i, ∑ j, (q i j)^2
  let B : Fin d → ℚ := fun i => q i 2 * q i 3 + q i 1 * q i 2 + q i 0 * q i 1 - q i 3 * q i 0
  let T : ℚ := ∑ i, B i
  have hS : (S : ℝ) = ∑ i, coordinateWeight (a i).val := by simp [S,coordinateWeight,hq]
  have hV : vectorNormSq (fun i => dyadicValue (a i).val) = (S : ℝ) + (T : ℝ) * Real.sqrt 2 := by
    calc
      _ = ∑ i, (coordinateWeight (a i).val + (B i : ℝ) * Real.sqrt 2) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [B,hq] using (conjugation_norm_formulas (a i)).2.2
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,hS]; simp [T]
  obtain ⟨m,hm⟩ := integerNorm
  by_cases ht : (T : ℝ) = 0
  · simpa [ht,hS] using hV.symm
  · exfalso
    apply irrational_sqrt_two.ne_rat (((m : ℚ) - S) / T)
    push_cast
    apply (eq_div_iff ht).2
    linarith only [hm,hV]

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
