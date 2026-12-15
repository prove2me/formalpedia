-- Prove2me | solution 1 for PrivInfoHier.Main.eq_B_9
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:36:13.519862+00:00
-- url     : https://prove2.me/submissions/c37b72c3-4066-4213-98e6-48b82066614d

import Mathlib
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_5a.hex_c6.Def_PrivInfoHier_Main_Filter
import Definitions.hex_0b.hex_b9.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open PrivInfoHier.Main

lemma noStrat_aux (A : RequestStrategy Empty (B1Out Bool)) : False := by
  have hM := A.isMarkov 0
  have h1 : (A.kernel 0 isEmptyElim) Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.2 inferInstance, measure_empty] at h1
  exact zero_ne_one h1

instance : IsEmpty (RequestStrategy Empty (B1Out Bool)) := ⟨noStrat_aux⟩

theorem solution : ¬ (∀ (𝒳 ℛ : Type) [MeasurableSpace ℛ] (nb : 𝒳 → 𝒳 → Prop)
    (hnd : ∃ x₀ x₀' : 𝒳, nb x₀ x₀' ∧ x₀ ≠ x₀')
    (θ : Set.Ioo (0 : ℝ) 1) (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (𝒵 : Type) [MeasurableSpace 𝒵] (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ) (hspec : IsSpecLevel T)
    (hvalid : IsValid (b1Process 𝒳 ℛ θ) nb ε δ μZ T),
    (∀ (x : 𝒳) (A : RequestStrategy ℛ (B1Out 𝒳)),
      filterClippedMean (b1Process 𝒳 ℛ θ) μZ T δ
        = ENNReal.ofReal (1 / (1 - δ)) *
            ∫⁻ u in Set.Ioc 0 (1 - δ), quantile (filterLaw (b1Process 𝒳 ℛ θ) A x μZ) T u) ∧
    filterClippedMean (b1Process 𝒳 ℛ θ) μZ T δ
      ≤ ENNReal.ofReal (1 + (1 / ((1 - δ) * Real.log (1 - θ.1))) *
          ∫ u in (0 : ℝ)..(1 - δ), Real.log (1 - δ / (1 - u))) ∧
    1 + (1 / ((1 - δ) * Real.log (1 - θ.1))) * ∫ u in (0 : ℝ)..(1 - δ), Real.log (1 - δ / (1 - u))
      = 1 - Real.binEntropy δ / ((1 - δ) * Real.log (1 - θ.1)) ∧
    1 - Real.binEntropy δ / ((1 - δ) * Real.log (1 - θ.1))
      = 1 + Real.binEntropy δ / ((1 - δ) * Real.log (1 / (1 - θ.1))) ∧
    1 + Real.binEntropy δ / ((1 - δ) * Real.log (1 / (1 - θ.1)))
      ≤ 1 + Real.binEntropy δ / (θ.1 * (1 - δ))) := by
  intro h
  have H := (h Bool Empty (fun a b => a ≠ b) ⟨true, false, by decide, by decide⟩
    ⟨1/2, by norm_num, by norm_num⟩ 1 (1/2) one_pos (by norm_num) (by norm_num)
    Unit (Measure.dirac ()) (fun _ => 0)
    (fun t => by
      by_cases ht : t ≤ 0
      · simp only [ht, Set.ofPred_true]; exact @MeasurableSet.univ _ (specSigma _ _ _)
      · simp only [ht, Set.ofPred_false]; exact @MeasurableSet.empty _ (specSigma _ _ _))
    (fun A => (noStrat_aux A).elim)).2.1
  have htop : filterClippedMean (b1Process Bool Empty ⟨1/2, by norm_num, by norm_num⟩)
      (Measure.dirac ()) (fun _ : Unit × Path Empty (B1Out Bool) => 0) (1/2) = ⊤ := by
    unfold filterClippedMean clippedMean
    exact iInf_of_empty _
  rw [htop, top_le_iff] at H
  exact ENNReal.ofReal_ne_top H
