-- Prove2me | solution 1 for DRConvexOpt.Spread.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:11.779487+00:00
-- url     : https://prove2.me/submissions/6700cb59-6c6a-4c0f-ac22-c7d1bd23d9ee

import Mathlib
import Definitions.hex_c6.hex_f1.Def_GenEmpLik_Expansion_huber
import Definitions.hex_e8.hex_22.Def_DRConvexOpt_Spread_Huber

set_option maxHeartbeats 4000000

open MeasureTheory
open DRConvexOpt.Spread
open GenEmpLik.Expansion

namespace Round5Huber4d70f4a7

lemma huber_nonneg (δ z : ℝ) (hδ : 0 < δ) : 0 ≤ huber δ z := by
  unfold huber
  split_ifs with h
  · positivity
  · have hmul := mul_nonneg hδ.le (sub_nonneg.mpr (not_le.mp h).le)
    nlinarith [sq_nonneg δ]

lemma huber_neg (δ z : ℝ) : huber δ (-z) = huber δ z := by
  simp [huber, abs_neg]

lemma huber_le_cost_pos (δ z u v s t : ℝ) (hδ : 0 < δ) (hz : 0 ≤ z)
    (he : z = u - v) (hs : s ≤ u) (ht : t ≤ v) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    huber δ z ≤ δ * (u - s) + s ^ 2 / 2 + δ * (v - t) + t ^ 2 / 2 := by
  subst z
  unfold huber
  rw [abs_of_nonneg hz]
  by_cases hzd : u - v ≤ δ
  · rw [if_pos hzd]
    have h1 := mul_nonneg (sub_nonneg.mpr hzd) (sub_nonneg.mpr hs)
    have h2 := mul_nonneg (add_nonneg hδ.le hz) (sub_nonneg.mpr ht)
    have h3 := mul_nonneg hz ht0
    nlinarith [sq_nonneg (s - (u - v)), sq_nonneg t]
  · rw [if_neg hzd]
    have h1 := mul_nonneg hδ.le (sub_nonneg.mpr ht)
    have h2 := mul_nonneg hδ.le (le_trans ht0 ht)
    nlinarith [sq_nonneg (s - δ), sq_nonneg t]

lemma huber_le_cost (δ z u v s t : ℝ) (hδ : 0 < δ)
    (he : z = u - v) (hs : s ≤ u) (ht : t ≤ v) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    huber δ z ≤ δ * (u - s) + s ^ 2 / 2 + δ * (v - t) + t ^ 2 / 2 := by
  by_cases hz : 0 ≤ z
  · exact huber_le_cost_pos δ z u v s t hδ hz he hs ht hs0 ht0
  · have hz' : 0 ≤ -z := by linarith
    have he' : -z = v - u := by linarith
    have h := huber_le_cost_pos δ (-z) v u t s hδ hz' he' ht hs ht0 hs0
    rw [huber_neg] at h
    nlinarith

lemma cost_parts (δ z : ℝ) (hδ : 0 < δ) :
    δ * (max z 0 - min (max z 0) δ) + (min (max z 0) δ) ^ 2 / 2 +
      δ * (max (-z) 0 - min (max (-z) 0) δ) + (min (max (-z) 0) δ) ^ 2 / 2 =
      huber δ z := by
  by_cases hz : 0 ≤ z
  · have hn : -z ≤ 0 := by linarith
    simp only [max_eq_left hz, max_eq_right hn, min_eq_left hδ.le]
    by_cases hzd : z ≤ δ
    · simp only [min_eq_left hzd, huber, abs_of_nonneg hz, if_pos hzd]
      ring
    · simp only [min_eq_right (le_of_not_ge hzd), huber, abs_of_nonneg hz, if_neg hzd]
      ring
  · have hz' : z ≤ 0 := le_of_not_ge hz
    have hn : 0 ≤ -z := by linarith
    simp only [max_eq_right hz', max_eq_left hn, min_eq_left hδ.le]
    by_cases hzd : -z ≤ δ
    · simp only [min_eq_left hzd, huber, abs_of_nonpos hz', if_pos hzd]
      ring
    · simp only [min_eq_right (le_of_not_ge hzd), huber, abs_of_nonpos hz', if_neg hzd]
      ring

lemma measurable_huber (δ : ℝ) : Measurable (fun z : ℝ => huber δ z) := by
  unfold huber
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (by fun_prop) (by fun_prop)

lemma measurable_constraints {nP : ℕ} (f : Fin nP → ℝ) (δ : ℝ) :
    MeasurableSet {ω : (Fin nP → ℝ) × (Fin 5 → ℝ) |
      δ * (ω.2 0 - ω.2 3) + ω.2 3 ^ 2 / 2 + δ * (ω.2 1 - ω.2 4) + ω.2 4 ^ 2 / 2 ≤ ω.2 2 ∧
      ω.2 3 ≤ ω.2 0 ∧ ω.2 4 ≤ ω.2 1 ∧ f ⬝ᵥ ω.1 = ω.2 0 - ω.2 1 ∧ ∀ k, 0 ≤ ω.2 k} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter
        ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
          (MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)))))

lemma forward {nP : ℕ} (f : Fin nP → ℝ) (δ g : ℝ) (hδ : 0 < δ)
    (μ : Measure ((Fin nP → ℝ) × (Fin 5 → ℝ))) (hμ : μ ∈ liftedHuberSet f δ g) :
    μ.map Prod.fst ∈ huberSet f δ g := by
  obtain ⟨hP, hw, hwg, hae⟩ := hμ
  have hfst : Measurable (Prod.fst : (Fin nP → ℝ) × (Fin 5 → ℝ) → (Fin nP → ℝ)) := measurable_fst
  have hg : Measurable (fun z : Fin nP → ℝ => f ⬝ᵥ z) := by fun_prop
  have hH : Measurable (fun z : Fin nP → ℝ => huber δ (f ⬝ᵥ z)) :=
    (measurable_huber δ).comp hg
  have hae' : ∀ᵐ ω ∂μ,
      δ * (ω.2 0 - ω.2 3) + ω.2 3 ^ 2 / 2 + δ * (ω.2 1 - ω.2 4) + ω.2 4 ^ 2 / 2 ≤ ω.2 2 ∧
      ω.2 3 ≤ ω.2 0 ∧ ω.2 4 ≤ ω.2 1 ∧ f ⬝ᵥ ω.1 = ω.2 0 - ω.2 1 ∧ ∀ k, 0 ≤ ω.2 k :=
    (ae_iff_measure_eq (measurable_constraints f δ).nullMeasurableSet).mpr (by rw [hae, measure_univ])
  have hbound : ∀ᵐ ω ∂μ, huber δ (f ⬝ᵥ ω.1) ≤ ω.2 2 := by
    filter_upwards [hae'] with ω h
    exact (huber_le_cost δ (f ⬝ᵥ ω.1) (ω.2 0) (ω.2 1) (ω.2 3) (ω.2 4) hδ
      h.2.2.2.1 h.2.1 h.2.2.1 (h.2.2.2.2 3) (h.2.2.2.2 4)).trans h.1
  have hi : Integrable (fun ω : (Fin nP → ℝ) × (Fin 5 → ℝ) => huber δ (f ⬝ᵥ ω.1)) μ := by
    apply Integrable.mono' hw (hH.comp hfst).aestronglyMeasurable
    filter_upwards [hbound] with ω h
    change ‖huber δ (f ⬝ᵥ ω.1)‖ ≤ ω.2 2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (huber_nonneg δ (f ⬝ᵥ ω.1) hδ)] using h
  have hint : Integrable (fun z : Fin nP → ℝ => huber δ (f ⬝ᵥ z)) (μ.map Prod.fst) :=
    (integrable_map_measure hH.aestronglyMeasurable hfst.aemeasurable).mpr hi
  refine ⟨Measure.isProbabilityMeasure_map hfst.aemeasurable, hint, ?_⟩
  rw [integral_map hfst.aemeasurable hH.aestronglyMeasurable, ← hwg]
  exact integral_mono_ae hi hw hbound

lemma backward {nP : ℕ} (f : Fin nP → ℝ) (δ g : ℝ) (hδ : 0 < δ)
    (ν : Measure (Fin nP → ℝ)) (hν : ν ∈ huberSet f δ g) :
    ∃ μ ∈ liftedHuberSet f δ g, μ.map Prod.fst = ν := by
  obtain ⟨hP, hint, hmean⟩ := hν
  let c : ℝ := g - ∫ z, huber δ (f ⬝ᵥ z) ∂ν
  have hc : 0 ≤ c := sub_nonneg.mpr hmean
  let a : (Fin nP → ℝ) → Fin 5 → ℝ := fun z =>
    ![max (f ⬝ᵥ z) 0, max (-(f ⬝ᵥ z)) 0, huber δ (f ⬝ᵥ z) + c,
      min (max (f ⬝ᵥ z) 0) δ, min (max (-(f ⬝ᵥ z)) 0) δ]
  let T : (Fin nP → ℝ) → (Fin nP → ℝ) × (Fin 5 → ℝ) := fun z => (z, a z)
  have hg : Measurable (fun z : Fin nP → ℝ => f ⬝ᵥ z) := by fun_prop
  have hH : Measurable (fun z : Fin nP → ℝ => huber δ (f ⬝ᵥ z)) :=
    (measurable_huber δ).comp hg
  have hU : Measurable (fun z : Fin nP → ℝ => max (f ⬝ᵥ z) 0) := by fun_prop
  have hV : Measurable (fun z : Fin nP → ℝ => max (-(f ⬝ᵥ z)) 0) := by fun_prop
  have hA : Measurable a := by
    refine measurable_pi_lambda _ ?_
    intro i
    fin_cases i
    · change Measurable (fun z : Fin nP → ℝ => max (f ⬝ᵥ z) 0)
      exact hU
    · change Measurable (fun z : Fin nP → ℝ => max (-(f ⬝ᵥ z)) 0)
      exact hV
    · change Measurable (fun z : Fin nP → ℝ => huber δ (f ⬝ᵥ z) + c)
      exact hH.add measurable_const
    · change Measurable (fun z : Fin nP → ℝ => min (max (f ⬝ᵥ z) 0) δ)
      exact hU.min measurable_const
    · change Measurable (fun z : Fin nP → ℝ => min (max (-(f ⬝ᵥ z)) 0) δ)
      exact hV.min measurable_const
  have hT : Measurable T := measurable_id.prodMk hA
  have hW : Measurable (fun ω : (Fin nP → ℝ) × (Fin 5 → ℝ) => ω.2 2) := by fun_prop
  have iW : Integrable ((fun ω : (Fin nP → ℝ) × (Fin 5 → ℝ) => ω.2 2) ∘ T) ν := by
    change Integrable (fun z => huber δ (f ⬝ᵥ z) + c) ν
    exact hint.add (integrable_const c)
  refine ⟨ν.map T, ⟨Measure.isProbabilityMeasure_map hT.aemeasurable,
    (integrable_map_measure hW.aestronglyMeasurable hT.aemeasurable).mpr iW, ?_, ?_⟩, ?_⟩
  · rw [integral_map hT.aemeasurable hW.aestronglyMeasurable]
    change (∫ z, huber δ (f ⬝ᵥ z) + c ∂ν) = g
    rw [integral_add hint (integrable_const c), integral_const, probReal_univ, one_smul]
    dsimp [c]
    ring
  · apply le_antisymm prob_le_one
    have hpre : T ⁻¹' {ω : (Fin nP → ℝ) × (Fin 5 → ℝ) |
        δ * (ω.2 0 - ω.2 3) + ω.2 3 ^ 2 / 2 + δ * (ω.2 1 - ω.2 4) + ω.2 4 ^ 2 / 2 ≤ ω.2 2 ∧
        ω.2 3 ≤ ω.2 0 ∧ ω.2 4 ≤ ω.2 1 ∧ f ⬝ᵥ ω.1 = ω.2 0 - ω.2 1 ∧ ∀ k, 0 ≤ ω.2 k} = Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      dsimp [T, a]
      refine ⟨?_, min_le_left _ _, min_le_left _ _, ?_, ?_⟩
      · rw [cost_parts δ (f ⬝ᵥ z) hδ]
        exact le_add_of_nonneg_right hc
      · rcases le_total 0 (f ⬝ᵥ z) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith : -(f ⬝ᵥ z) ≤ 0)]
          ring
        · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -(f ⬝ᵥ z))]
          ring
      · intro k
        fin_cases k
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact add_nonneg (huber_nonneg δ (f ⬝ᵥ z) hδ) hc
        · exact le_min (le_max_right _ _) hδ.le
        · exact le_min (le_max_right _ _) hδ.le
    calc (1 : ENNReal) = ν Set.univ := measure_univ.symm
      _ = ν (T ⁻¹' _) := by rw [hpre]
      _ ≤ _ := Measure.le_map_apply hT.aemeasurable _
  · rw [Measure.map_map measurable_fst hT]
    exact Measure.map_id

end Round5Huber4d70f4a7

theorem solution {nP : ℕ} (f : Fin nP → ℝ) (δ g : ℝ) (hδ : 0 < δ) (hg : 0 ≤ g) :
    huberSet f δ g = (fun μ => μ.map Prod.fst) '' liftedHuberSet f δ g := by
  ext ν
  constructor
  · intro hν
    exact Round5Huber4d70f4a7.backward f δ g hδ ν hν
  · rintro ⟨μ, hμ, rfl⟩
    exact Round5Huber4d70f4a7.forward f δ g hδ μ hμ

#print axioms solution
