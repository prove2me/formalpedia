-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.pairIncrementStationary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:22:32.118243+00:00
-- url     : https://prove2.me/submissions/0a8acf00-d5f4-4857-82fe-691e7df9072b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun w => (L.X t w-L.X s w,count T t w-count T s w)) =
      P.map (fun w => (L.X (t-s) w,count T (t-s) w)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  obtain ⟨_,hTm,_,hN,hAdapt,hInd,_⟩ := hT
  let trace (w : Ω) : ℕ → ℝ≥0 := fun n => T n w
  let S := Set.range trace
  let κ (w : Ω) : S := ⟨trace w,⟨w,rfl⟩⟩
  let C (u : ℝ≥0) (z : S) := Nat.card {n : ℕ // z.val n ≤ u}
  have hmκ : Measurable κ := (measurable_pi_lambda _ hTm).subtype_mk
  have hm (u : ℝ≥0) : Measurable (C u) := by
    refine measurable_of_Ioi fun n => ?_
    have h : (C u) ⁻¹' Ioi n = {z : S | z.val n ≤ u} := by
      ext z
      obtain ⟨w,hw⟩ := z.property
      change n < C u z ↔ z.val n ≤ u
      rw [← hw]
      have h' : C u z = count T u w := by simp [C,← hw,trace,count]
      rw [h']
      exact (hCount w n u).symm
    rw [h]
    exact measurableSet_le ((measurable_pi_apply n).comp measurable_subtype_coe) measurable_const
  have hI : IndepFun κ (fun w u => L.X u w) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    obtain ⟨A',hA',rfl⟩ := hA
    exact hInd.measure_inter_preimage_eq_mul A' B hA' hB
  have hR (u : ℝ≥0) : Measurable (L.X u) := (L.adapted u).mono (𝓕.le u) le_rfl
  change P.map (fun w => (L.X t w-L.X s w,C t (κ w)-C s (κ w))) =
    P.map (fun w => (L.X (t-s) w,C (t-s) (κ w)))
  have hh₁ := (hI.symm.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
      ((hm t).sub (hm s))).map_prod_eq_prod_map_map
      ((hR t).sub (hR s)).aemeasurable (((hm t).sub (hm s)).comp hmκ).aemeasurable
  have hh₂ := (hI.symm.comp (measurable_pi_apply (t-s)) (hm (t-s))).map_prod_eq_prod_map_map
      (hR (t-s)).aemeasurable ((hm (t-s)).comp hmκ).aemeasurable
  simp only [Pi.sub_apply,Function.comp_apply] at hh₁ hh₂
  have hStat : P.map (L.X t - L.X s) = P.map (L.X (t-s)) :=
    (L.stationaryIncrements s t hst).map_eq
  rw [hh₁,hh₂,hStat]
  congr 1
  change P.map (fun w => count T t w-count T s w) = P.map (count T (t-s))
  have hs := hN.increment_poisson s (t-s)
  have ht := hN.increment_poisson 0 (t-s)
  simp only [add_tsub_cancel_of_le hst] at hs
  rw [hN.start_zero] at ht
  simp at ht
  exact hs.trans ht.symm

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false
