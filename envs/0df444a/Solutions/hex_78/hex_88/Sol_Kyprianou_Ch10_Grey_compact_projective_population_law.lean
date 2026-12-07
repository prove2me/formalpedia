-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_projective_population_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:46:31.768913+00:00
-- url     : https://prove2.me/submissions/048e5606-c8a1-4a4d-8b66-1b9b007bcab2

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem solution {ι : Type} (P : ∀ J : Finset ι, ProbabilityMeasure (J → ℝ≥0∞))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ≥0∞)
      (fun J => (P J : Measure (J → ℝ≥0∞)))) :
    ∃ ν : Measure (ι → ℝ≥0∞), IsProbabilityMeasure ν ∧
      ∀ J : Finset ι, ν.map J.restrict = (P J : Measure (J → ℝ≥0∞)) := by
  classical
  let Path := ι → ℝ≥0∞
  let mprod : MeasurableSpace Path := inferInstance
  letI : MeasurableSpace Path := borel Path
  letI : BorelSpace Path := ⟨rfl⟩
  let F (J : Finset ι) (ν : ProbabilityMeasure Path) :=
    ProbabilityMeasure.map ν (J.continuous_restrict (A := fun _ : ι => ℝ≥0∞)).measurable.aemeasurable
  let C (J : Finset ι) := {ν : ProbabilityMeasure Path | F J ν = P J}
  have hcl (J : Finset ι) : IsClosed (C J) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (J.continuous_restrict (A := fun _ : ι => ℝ≥0∞))) continuous_const
  have hne (J : Finset ι) : (C J).Nonempty := by
    let e : (J → ℝ≥0∞) → Path := fun f j => if h : j ∈ J then f ⟨j,h⟩ else 0
    have he : Continuous e := by
      apply continuous_pi
      intro j
      by_cases hj : j ∈ J
      · simpa [e,hj] using (continuous_apply (⟨j,hj⟩ : J))
      · simpa [e,hj] using (continuous_const : Continuous (fun _ : J → ℝ≥0∞ => (0 : ℝ≥0∞)))
    refine ⟨ProbabilityMeasure.map (P J) he.measurable.aemeasurable,?_⟩
    change F J _ = P J
    apply Subtype.ext
    change (((P J : Measure (J → ℝ≥0∞)).map e).map J.restrict) = _
    rw [Measure.map_map (J.continuous_restrict (A := fun _ : ι => ℝ≥0∞)).measurable he.measurable]
    have hid : J.restrict ∘ e = id := by
      funext f j
      simp [e,Finset.restrict,j.property]
    rw [hid,Measure.map_id]
    rfl
  have hsub (I J : Finset ι) (hJI : J ⊆ I) : C I ⊆ C J := by
    intro ν hν
    have H := congrArg Subtype.val (show F I ν = P I from hν)
    change (ν : Measure Path).map I.restrict = (P I : Measure (I → ℝ≥0∞)) at H
    change F J ν = P J
    apply Subtype.ext
    change (ν : Measure Path).map J.restrict = _
    let r : (I → ℝ≥0∞) → (J → ℝ≥0∞) := Finset.restrict₂ (π := fun _ : ι => ℝ≥0∞) hJI
    have hr : Measurable r := (Finset.continuous_restrict₂ (A := fun _ : ι => ℝ≥0∞) hJI).measurable
    have hh : (P J : Measure (J → ℝ≥0∞)) = (P I : Measure (I → ℝ≥0∞)).map r := by
      simpa only using hP I J hJI
    have hh' : ((ν : Measure Path).map I.restrict).map r =
        (P I : Measure (I → ℝ≥0∞)).map r := congrArg (Measure.map r) H
    have he : ((ν : Measure Path).map I.restrict).map r =
        (ν : Measure Path).map J.restrict :=
      Measure.map_map hr (I.continuous_restrict (A := fun _ : ι => ℝ≥0∞)).measurable
    exact he.symm.trans (hh'.trans hh.symm)
  have hdir : Directed (· ⊇ ·) C := fun I J => ⟨I ∪ J,
    hsub _ _ Finset.subset_union_left,hsub _ _ Finset.subset_union_right⟩
  obtain ⟨ν,hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun J => (hcl J).isCompact) hcl
  have hμ : @Measurable Path Path (borel Path) mprod id := by
    apply Measurable.of_comap_le
    simpa [mprod] using (pi_le_borel_pi (X := fun _ : ι => ℝ≥0∞))
  let μ : @Measure Path mprod := @Measure.map Path Path (borel Path) mprod id ν
  have hprob : @IsProbabilityMeasure Path mprod μ := by
    constructor
    change (@Measure.map Path Path (borel Path) mprod id ν) univ = 1
    rw [Measure.map_apply hμ (@MeasurableSet.univ Path mprod), preimage_id]
    exact measure_univ
  refine ⟨μ,hprob,?_⟩
  intro J
  have H := congrArg Subtype.val (show F J ν = P J from mem_iInter.mp hν J)
  change (ν : Measure Path).map J.restrict = (P J : Measure (J → ℝ≥0∞)) at H
  change @Measure.map Path (J → ℝ≥0∞) mprod _ J.restrict μ = _
  have hJ : @Measurable Path (J → ℝ≥0∞) mprod _ J.restrict := Finset.measurable_restrict _
  change @Measure.map Path (J → ℝ≥0∞) mprod _ J.restrict
    (@Measure.map Path Path (borel Path) mprod id ν) = _
  rw [Measure.map_map hJ hμ]
  exact H
