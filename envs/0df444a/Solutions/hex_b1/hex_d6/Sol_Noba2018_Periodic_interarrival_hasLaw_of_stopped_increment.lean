-- Prove2me | solution 1 for Noba2018.Periodic.interarrival_hasLaw_of_stopped_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:02.764564+00:00
-- url     : https://prove2.me/submissions/215c4503-d251-466e-b965-294492e939d5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- After an observation has occurred, having no new observations in a time
interval is exactly the survival event for the next interarrival gap. This
transfers the stopped Poisson increment law into the exponential gap law. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hInc : ∀ n : ℕ, ∀ u : ℝ≥0,
      HasLaw (fun ω => count T (T n ω+u) ω-count T (T n ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P)
    (n : ℕ) :
    HasLaw (fun ω => (T (n+1) ω : ℝ)-(T n ω : ℝ)) (expMeasure r) P := by
  letI : IsProbabilityMeasure P := L.isProbability
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hT.1
  let F := fun ω => (T (n+1) ω : ℝ)-(T n ω : ℝ)
  let N := count T
  have hm : Measurable F :=
    (measurable_subtype_coe.comp (hT.2.1 (n+1))).sub
      (measurable_subtype_coe.comp (hT.2.1 n))
  letI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hMono (ω : Ω) : T n ω < T (n+1) ω := (hT.2.2.1 ω).2.1 (Nat.lt_succ_self n)
  have hc (ω : Ω) : N (T n ω) ω = n+1 := by
    have h₁ : n < N (T n ω) ω := (hCount ω n _).1 le_rfl
    have h₂ : ¬ n+1 < N (T n ω) ω :=
      fun h => (not_le_of_gt (hMono ω)) ((hCount ω (n+1) _).2 h)
    omega
  refine ⟨hm.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext s
  rw [cdf_eq_real,cdf_expMeasure_eq hT.1,map_measureReal_apply hm measurableSet_Iic]
  by_cases hs : 0 ≤ s
  · rw [if_pos hs]
    let t := Real.toNNReal s
    have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs
    have he : (F ⁻¹' Iic s)ᶜ = {ω | N (T n ω+t) ω-N (T n ω) ω = 0} := by
      ext ω
      simp only [mem_compl_iff,mem_preimage,mem_Iic,not_le,mem_setOf_eq]
      rw [Nat.sub_eq_zero_iff_le, hc, ← not_lt, ← hCount ω (n+1) (T n ω+t), not_le]
      change s < (T (n+1) ω : ℝ) - (T n ω : ℝ) ↔
        (T n ω : ℝ) + (t : ℝ) < (T (n+1) ω : ℝ)
      rw [hts]
      constructor <;> intro h <;> linarith
    have hTail :
        P.real {ω | N (T n ω+t) ω-N (T n ω) ω = 0} = Real.exp (-(r*s)) := by
      rw [(hInc n t).measureReal_eq (p := fun k : ℕ => k = 0) (measurableSet_singleton _)]
      change (poissonMeasure (Real.toNNReal r*t)).real ({0} : Set ℕ) = _
      rw [poissonMeasure_real_singleton]
      simp [hts, Real.coe_toNNReal _ hT.1.le]
    rw [← he, measureReal_compl (hm measurableSet_Iic),probReal_univ] at hTail
    linarith
  · rw [if_neg hs]
    have hEmpty : F ⁻¹' Iic s = ∅ := by
      ext ω
      simp only [mem_preimage,mem_Iic,mem_empty_iff_false]
      have hFnon : 0 ≤ F ω := sub_nonneg.mpr (show (T n ω : ℝ) ≤ (T (n+1) ω : ℝ) from (hMono ω).le)
      exact ⟨fun h => hs (hFnon.trans h), False.elim⟩
    simp [hEmpty]


