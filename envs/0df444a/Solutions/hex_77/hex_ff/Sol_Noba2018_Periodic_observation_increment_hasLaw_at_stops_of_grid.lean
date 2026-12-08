-- Prove2me | solution 1 for Noba2018.Periodic.observation_increment_hasLaw_at_stops_of_grid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:02.78791+00:00
-- url     : https://prove2.me/submissions/3f5b826d-b379-4a33-b929-25e8f1d1664e

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Extend finite stopping-grid increment laws to any actual finite stopping time.
The sample path count is locally constant from the right, so the approximation
gives eventual equality of the random increments, not merely a weak limit. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hRight : ∀ ω t, (fun s => count T s ω) =ᶠ[𝓝[Ici t] t] (fun _ => count T t ω))
    (hGridLaw : ∀ S : Ω → ℝ≥0, ∀ grid : Finset ℝ≥0, (∀ ω, S ω ∈ grid) →
      (∀ s ∈ grid, MeasurableSet[𝓕 s] {ω | S ω = s}) → ∀ u : ℝ≥0,
      HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P)
    (hLim : ∀ (ν : Measure ℕ) (K : ℕ → Ω → ℕ) (Y : Ω → ℕ),
      (∀ n, Measurable (K n)) → Measurable Y → (∀ n, HasLaw (K n) ν P) →
      (∀ ω, ∀ᶠ n in atTop, K n ω = Y ω) → HasLaw Y ν P)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hStop : IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
      (poissonMeasure (Real.toNNReal r*u)) P := by
  let N := count T
  have hmN : Measurable (Function.uncurry N) := by
    refine measurable_of_Ioi fun n => ?_
    have he : Function.uncurry N ⁻¹' Ioi n = {z : ℝ≥0 × Ω | T n z.2 ≤ z.1} := by
      ext z
      exact (hCount z.2 n z.1).symm
    rw [he]
    exact measurableSet_le ((hT.2.1 n).comp measurable_snd) measurable_fst
  let effect := fun (τ : Ω → ℝ≥0) ω => N (τ ω+u) ω-N (τ ω) ω
  have hmEffect (τ : Ω → ℝ≥0) (hm : Measurable τ) : Measurable (effect τ) :=
    (hmN.comp ((hm.add measurable_const).prodMk measurable_id)).sub
      (hmN.comp (hm.prodMk measurable_id))
  let ν := poissonMeasure (Real.toNNReal r*u)
  have hBounded (τ : Ω → ℝ≥0) (hτm : Measurable τ)
      (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
      (M : ℝ≥0) (hM : ∀ ω, τ ω ≤ M) : HasLaw (effect τ) ν P := by
    obtain ⟨G,grid,hG,hCell,hLower,hConv⟩ :=
      bounded_stopping_dyadic_grid_approximation 𝓕 τ hτ M hM
    have hmG (n : ℕ) : Measurable (G n) := by
      intro A hA
      have he : G n ⁻¹' A = ⋃ s ∈ grid n, {ω | G n ω = s} ∩ (if s ∈ A then univ else ∅) := by
        ext ω
        constructor
        · intro hω
          change G n ω ∈ A at hω
          exact mem_iUnion.2 ⟨G n ω,mem_iUnion.2 ⟨hG n ω,rfl,by simp [hω]⟩⟩
        · intro hω
          rcases mem_iUnion.1 hω with ⟨s,hs⟩
          rcases mem_iUnion.1 hs with ⟨_,hEq,hB⟩
          change G n ω = s at hEq
          by_cases h : s ∈ A
          · show G n ω ∈ A; rwa [hEq]
          · simp [h] at hB
      rw [he]
      refine (grid n).measurableSet_biUnion fun s hs => (𝓕.le _ _ (hCell n s hs)).inter ?_
      split <;> simp
    refine hLim ν (fun n => effect (G n)) (effect τ)
      (fun n => hmEffect _ (hmG n)) (hmEffect _ hτm) (fun n => hGridLaw _ _ (hG n) (hCell n) u) ?_
    intro ω
    have h₀ : Tendsto (fun n => G n ω) atTop (𝓝[Ici (τ ω)] (τ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hConv ω,Eventually.of_forall (hLower ω)⟩
    have h₁ : Tendsto (fun n => G n ω+u) atTop (𝓝[Ici (τ ω+u)] (τ ω+u)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(hConv ω).add tendsto_const_nhds,Eventually.of_forall fun n => add_le_add_left (hLower ω n) _⟩
    filter_upwards [h₀.eventually (hRight ω (τ ω)),h₁.eventually (hRight ω (τ ω+u))]
      with n hStart hEnd
    change N (G n ω) ω = N (τ ω) ω at hStart
    change N (G n ω+u) ω = N (τ ω+u) ω at hEnd
    simp [effect,hStart,hEnd]
  let Sclip := fun (k : ℕ) ω => min (S ω) (k : ℝ≥0)
  have hmClip (k : ℕ) : Measurable (Sclip k) := hmS.min measurable_const
  have hStopClip (k : ℕ) : IsStoppingTime 𝓕 (fun ω => (Sclip k ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[𝓕 t] {ω | (Sclip k ω : WithTop ℝ≥0) ≤ t}
    have hEq : {ω | (Sclip k ω : WithTop ℝ≥0) ≤ t} =
        (if (k : ℝ≥0) ≤ t then univ else {ω | (S ω : WithTop ℝ≥0) ≤ t}) := by
      by_cases h : (k : ℝ≥0) ≤ t <;> ext ω <;> simp only [Sclip,Set.mem_setOf_eq,h,ite_false,ite_true,WithTop.coe_le_coe,Set.mem_univ,min_le_iff,or_true,or_false]
    rw [hEq]
    split
    · exact MeasurableSet.univ
    · exact hStop t
  refine hLim ν (fun k => effect (Sclip k)) (effect S)
    (fun k => hmEffect _ (hmClip k)) (hmEffect _ hmS)
    (fun k => hBounded _ (hmClip k) (hStopClip k) k (fun _ => min_le_right _ _)) ?_
  intro ω
  obtain ⟨k,hk⟩ := exists_nat_ge (S ω)
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [effect,Sclip,min_eq_left (hk.trans (Nat.cast_le.mpr hn))]


