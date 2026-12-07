-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_population_path_cluster
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:48.018194+00:00
-- url     : https://prove2.me/submissions/34c0e4fb-1de5-4480-982f-d9e1a1214aac

import Theorems.hex_78.hex_88.Thm_Kyprianou_Ch10_Grey_compact_projective_population_law
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem solution {ι : Type} (P : ℕ → ProbabilityMeasure (ι → ℝ≥0∞)) :
    ∃ (ν : ProbabilityMeasure (ι → ℝ≥0∞)) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∀ J : Finset ι,
        Tendsto (fun n => (P n).map (Finset.measurable_restrict J).aemeasurable) (U : Filter ℕ)
          (nhds (ν.map (Finset.measurable_restrict J).aemeasurable)) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F (J : Finset ι) (n : ℕ) := (P n).map (Finset.measurable_restrict J).aemeasurable
  have hC (J : Finset ι) : ∃ p : ProbabilityMeasure (J → ℝ≥0∞),
      Tendsto (F J) (U : Filter ℕ) (nhds p) := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (F J)) (by simp)
    exact ⟨p,hp⟩
  choose Q hQ using hC
  have hProj : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ≥0∞)
      (fun J => (Q J : Measure (J → ℝ≥0∞))) := by
    intro I J hJI
    let r : (I → ℝ≥0∞) → (J → ℝ≥0∞) := Finset.restrict₂ (π := fun _ : ι => ℝ≥0∞) hJI
    let G := fun q : ProbabilityMeasure (I → ℝ≥0∞) => q.map
      (Finset.measurable_restrict₂ (X := fun _ : ι => ℝ≥0∞) hJI).aemeasurable
    have hC : Continuous G :=
      ProbabilityMeasure.continuous_map (Finset.continuous_restrict₂ (A := fun _ : ι => ℝ≥0∞) hJI)
    have hT := hC.continuousAt.tendsto.comp (hQ I)
    have he (n : ℕ) : G (F I n) = F J n := by
      apply Subtype.ext
      change (((P n : Measure (ι → ℝ≥0∞)).map I.restrict).map r) =
        (P n : Measure (ι → ℝ≥0∞)).map J.restrict
      exact Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ι => ℝ≥0∞) hJI)
        (Finset.measurable_restrict I)
    have he' : Q J = G (Q I) := tendsto_nhds_unique (hQ J)
      (hT.congr' (Eventually.of_forall he))
    exact congrArg Subtype.val he'
  obtain ⟨μ,hμ,hEq⟩ := Kyprianou.Ch10.Grey.compact_projective_population_law Q hProj
  let ν : ProbabilityMeasure (ι → ℝ≥0∞) := ⟨μ,hμ⟩
  refine ⟨ν,U,Ultrafilter.of_le _,?_⟩
  intro J
  have HH : ν.map (Finset.measurable_restrict J).aemeasurable = Q J := Subtype.ext (hEq J)
  rw [HH]
  exact hQ J
