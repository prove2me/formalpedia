-- Prove2me | solution 1 for Noba2018.Periodic.first_observation_hasLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:45.503497+00:00
-- url     : https://prove2.me/submissions/9d8c1d3a-5893-4567-9267-9b54aef87cd4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The probability of no observations by time t is the zero-count Poisson mass.
Consequently the first observation, as a real random variable, has the source
exponential distribution. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P := by
  obtain ⟨hr,hTm,hp,hC,hA,_,_⟩ := hT
  letI : IsProbabilityMeasure P := L.isProbability
  let E := fun ω => (T 0 ω : ℝ)
  have he : Measurable E := measurable_subtype_coe.comp (hTm 0)
  letI : IsProbabilityMeasure (P.map E) := Measure.isProbabilityMeasure_map he.aemeasurable
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine ⟨he.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext s
  rw [cdf_eq_real, cdf_expMeasure_eq hr, map_measureReal_apply he measurableSet_Iic]
  by_cases hs : 0 ≤ s
  · rw [if_pos hs]
    let t := Real.toNNReal s
    have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs
    have h1 (ω : Ω) : t < T 0 ω ↔ count T t ω = 0 := by
      obtain ⟨_,hmono,htop⟩ := hp ω
      have hex : ∃ k, t < T k ω := by
        obtain ⟨k,hk⟩ := ((tendsto_atTop.1 htop (t+1)).exists)
        exact ⟨k, (lt_add_of_pos_right _ zero_lt_one).trans_le hk⟩
      let k := Nat.find hex
      have hk : t < T k ω := Nat.find_spec hex
      have hk' (j : ℕ) : T j ω ≤ t ↔ j < k := by
        exact ⟨fun hj => lt_of_not_ge (fun h => (not_le_of_gt (hk.trans_le (hmono.monotone h))) hj),
          fun hj => le_of_not_gt (Nat.find_min hex hj)⟩
      have hc : count T t ω = k := by
        unfold count
        let e : {j : ℕ // T j ω ≤ t} ≃ Fin k :=
          { toFun := fun j => ⟨j.1, (hk' j.1).mp j.2⟩
            invFun := fun j => ⟨j.1, (hk' j.1).mpr j.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa using Nat.card_congr e
      rw [hc, ← not_le, hk', Nat.not_lt, Nat.le_zero]
    have hPre : (E ⁻¹' Iic s)ᶜ = count T t ⁻¹' ({0} : Set ℕ) := by
      ext ω
      simp only [mem_compl_iff, mem_preimage, mem_Iic, mem_singleton_iff, not_le, E]
      rw [← hts]
      exact h1 ω
    have hN : Measurable (count T t) := hA.measurable
    have hmap : P.map (count T t) = poissonMeasure (Real.toNNReal r * t) := by
      simpa [hC.start_zero, Nat.sub_zero] using hC.increment_poisson 0 t
    have hTail : P.real ((E ⁻¹' Iic s)ᶜ) = Real.exp (-(r * s)) := by
      rw [hPre, ← map_measureReal_apply hN (measurableSet_singleton _), hmap,
        poissonMeasure_real_singleton]
      simp [hts, Real.coe_toNNReal _ hr.le]
    rw [measureReal_compl (he measurableSet_Iic), probReal_univ] at hTail
    linarith
  · rw [if_neg hs]
    have hSet : E ⁻¹' Iic s = ∅ := by
      ext ω
      simp only [mem_preimage,mem_Iic,mem_empty_iff_false]
      exact ⟨fun h => hs ((T 0 ω).2.trans h), False.elim⟩
    simp [hSet]


