-- Prove2me | solution 1 for Mata2024.Bridges.adaptedCeilingPathVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:46:07.332119+00:00
-- url     : https://prove2.me/submissions/b9182837-0aef-490f-bf95-3af617a9c167

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A) :
    let d (k : ℕ) (t : ℝ≥0) := (Nat.ceil ((t:ℝ)*(2:ℝ)^k):ℝ≥0)/(2:ℝ≥0)^k
    let B (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun k => A (d k t) ω)
    Adapted F B ∧ ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s => A s ω) (Ici t) t → B t ω = A t ω := by
  dsimp only
  let d (k : ℕ) (t : ℝ≥0) := (Nat.ceil ((t:ℝ)*(2:ℝ)^k):ℝ≥0)/(2:ℝ≥0)^k
  let B (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun k => A (d k t) ω)
  have htend (t : ℝ≥0) : Tendsto (fun k => d k t) atTop (𝓝 t) :=
    AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t
  refine ⟨?_,?_⟩
  · intro t
    have H (s : ℝ≥0) (hs : t < s) : Measurable[F s] (B t) := by
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((htend t).eventually_lt_const hs)
      have hm (n : ℕ) : Measurable[F s] (A (d (n+N) t)) :=
        (hA _).mono (F.mono (hN _ (Nat.le_add_left _ _)).le) le_rfl
      have hB (ω : Ω) : B t ω = limUnder atTop (fun n => A (d (n+N) t) ω) := by
        unfold B limUnder
        congr 1
        calc
          map (fun k => A (d k t) ω) atTop =
              map (fun k => A (d k t) ω) (map (fun n : ℕ => n+N) atTop) :=
            congrArg _ (map_add_atTop_eq_nat N).symm
          _ = _ := by rw [Filter.map_map]; rfl
      letI : MeasurableSpace Ω := F s
      have hh := (StronglyMeasurable.limUnder (l:=atTop) (fun n => (hm n).stronglyMeasurable)).measurable
      simpa only [← hB] using hh
    intro s hs
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
    exact MeasurableSpace.measurableSet_iInf.mpr fun u =>
      MeasurableSpace.measurableSet_iInf.mpr fun hu => H u hu hs
  · intro ω t ht
    have hge (k : ℕ) : t ≤ d k t := by
      unfold d
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.le_ceil ((t:ℝ)*(2:ℝ)^k)
    have h : Tendsto (fun k => d k t) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend t,Eventually.of_forall hge⟩
    exact (ht.tendsto.comp h).limUnder_eq
