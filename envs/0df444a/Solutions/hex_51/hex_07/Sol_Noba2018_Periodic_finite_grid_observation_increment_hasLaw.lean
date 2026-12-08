-- Prove2me | solution 1 for Noba2018.Periodic.finite_grid_observation_increment_hasLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:45.498958+00:00
-- url     : https://prove2.me/submissions/a83180f0-b539-4313-8e6d-71fd4e6a80c8

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Patch the deterministic increment-law factorisations over a finite
stopping grid. Only its earlier-filtration fibres, not independence of
the entire stop from all observations, are needed. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (S : Ω → ℝ≥0) (grid : Finset ℝ≥0) (hGrid : ∀ ω, S ω ∈ grid)
    (hCell : ∀ s ∈ grid, MeasurableSet[𝓕 s] {ω | S ω = s})
    (u : ℝ≥0)
    (hInc : ∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      (P.restrict A).map (fun ω => count T (s+u) ω-count T s ω) =
        P A • poissonMeasure (Real.toNNReal r*u)) :
    HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
      (poissonMeasure (Real.toNNReal r*u)) P := by
  letI : IsProbabilityMeasure P := L.isProbability
  let N := count T
  let K := fun ω => N (S ω+u) ω - N (S ω) ω
  let C := fun s : ℝ≥0 => {ω | S ω = s}
  let d := fun s ω => N (s+u) ω - N s ω
  have hm dtime : Measurable (d dtime) := hT.2.2.2.2.1.measurable.sub hT.2.2.2.2.1.measurable
  have hCm (s : ℝ≥0) (hs : s ∈ grid) : MeasurableSet (C s) := 𝓕.le _ _ (hCell s hs)
  have he (B : Set ℕ) : K ⁻¹' B = ⋃ s ∈ grid, d s ⁻¹' B ∩ C s := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.2 ⟨S ω, mem_iUnion.2 ⟨hGrid ω,hω,rfl⟩⟩
    · intro hω
      rcases mem_iUnion.1 hω with ⟨s,hs⟩
      rcases mem_iUnion.1 hs with ⟨_,hB,hC⟩
      change S ω = s at hC
      change d s ω ∈ B at hB
      change K ω ∈ B
      simpa only [K, hC, d] using hB
  have hk : Measurable K := by
    intro B hB
    rw [he]
    exact grid.measurableSet_biUnion fun s hs => ((hm s) hB).inter (hCm s hs)
  refine ⟨hk.aemeasurable,?_⟩
  ext1 B hB
  rw [Measure.map_apply hk hB, he]
  have hDis : PairwiseDisjoint (↑grid : Set ℝ≥0) C := by
    intro s _ z _ hsz
    refine disjoint_left.2 fun ω hs hz => hsz (hs.symm.trans hz)
  have hDis' : PairwiseDisjoint (↑grid : Set ℝ≥0) (fun s => d s ⁻¹' B ∩ C s) :=
    fun s hs z hz hsz => (hDis hs hz hsz).mono inter_subset_right inter_subset_right
  rw [measure_biUnion_finset hDis' (fun s hs => ((hm s) hB).inter (hCm s hs))]
  have hCells : (⋃ s ∈ grid, C s) = univ := eq_univ_of_forall fun ω =>
    mem_iUnion.2 ⟨S ω,mem_iUnion.2 ⟨hGrid ω,rfl⟩⟩
  have hTot : (∑ s ∈ grid, P (C s)) = 1 := by
    rw [← measure_biUnion_finset hDis hCm, hCells, measure_univ]
  have hPiece (s : ℝ≥0) (hs : s ∈ grid) :
      P (d s ⁻¹' B ∩ C s) = P (C s) * poissonMeasure (Real.toNNReal r*u) B := by
    have := congrArg (fun m : Measure ℕ => m B) (hInc s (C s) (hCell s hs))
    change ((P.restrict (C s)).map (d s)) B = _ at this
    rw [Measure.map_apply (hm s) hB, Measure.restrict_apply ((hm s) hB),
      Measure.smul_apply, smul_eq_mul] at this
    exact this
  rw [Finset.sum_congr rfl hPiece, ← Finset.sum_mul, hTot, one_mul]


