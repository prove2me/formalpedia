-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PoissonCutoffDifferenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:53:31.052805+00:00
-- url     : https://prove2.me/submissions/06d80c73-850f-4bfc-b132-e49872e08aa7

import Theorems.hex_5d.hex_3b.Thm_Kyprianou_Ch02_prmFiniteRegionMarkedIntegrableAllTimesAEV1
import Theorems.hex_51.hex_ae.Thm_Kyprianou_Ch04_zeroTimeRestrictionIccIocV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- A zero-time-null PRM gives the compensated intermediate band as the difference of two strict cutoff integrals. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0)
    (η ε : ℝ) (hη : 0 < η) (hηε : η < ε) (hε : ε < 1) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ᵐ ω ∂P, ∀ t : NNReal, A η t ω - A ε t ω =
      (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | η < |x| ∧ |x| ≤ ε},
        z.2 ∂(N.N ω)) - (t:ℝ)*∫ x in {x : ℝ | η < |x| ∧ |x| ≤ ε}, x ∂ν := by
  intro A
  let B : Set ℝ := {x | η < |x| ∧ |x| < 1}
  let C : Set ℝ := {x | ε < |x| ∧ |x| < 1}
  let D : Set ℝ := {x | η < |x| ∧ |x| ≤ ε}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_id.abs).inter
    (measurableSet_lt measurable_id.abs measurable_const)
  have hC : MeasurableSet C := (measurableSet_lt measurable_const measurable_id.abs).inter
    (measurableSet_lt measurable_id.abs measurable_const)
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_id.abs).inter
    (measurableSet_le measurable_id.abs measurable_const)
  have hfin : ν B < ⊤ := (measure_mono (show B ⊆ {x | η ≤ |x|} from
    fun x hx => hx.1.le)).trans_lt (hν.measure_setOf_abs_ge_lt_top hη)
  have hCD : C ∪ D = B := by
    ext x
    change (ε < |x| ∧ |x| < 1) ∨ (η < |x| ∧ |x| ≤ ε) ↔ η < |x| ∧ |x| < 1
    constructor
    · rintro (h | h)
      · exact ⟨hηε.trans h.1,h.2⟩
      · exact ⟨h.1,h.2.trans_lt hε⟩
    · intro h
      exact (lt_or_ge ε |x|).elim (fun he => Or.inl ⟨he,h.2⟩)
        (fun he => Or.inr ⟨h.1,he⟩)
  have hdis : Disjoint C D := Set.disjoint_left.mpr fun x hx hy =>
    (not_le_of_gt hx.1) hy.2
  have hCs : C ⊆ B := by rw [← hCD]; exact subset_union_left
  have hDs : D ⊆ B := by rw [← hCD]; exact subset_union_right
  have : IsFiniteMeasure (ν.restrict B) := ⟨by simpa using hfin⟩
  have hi : IntegrableOn (fun x : ℝ => x) B ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) measurable_id.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hB] with x hx
          rw [Real.norm_eq_abs]
          exact hx.2.le)
  have hsplit : (∫ x in B, x ∂ν) = (∫ x in C, x ∂ν) + ∫ x in D, x ∂ν := by
    rw [← hCD]
    exact setIntegral_union hdis hD (hi.mono_set hCs) (hi.mono_set hDs)

  filter_upwards [hZero, Kyprianou.Ch02.prmFiniteRegionMarkedIntegrableAllTimesAEV1
    P ν N B hB hfin] with ω hz hiω
  intro t
  let I := Ioc (0 : ℝ) (t : ℝ)
  have hu : I ×ˢ C ∪ I ×ˢ D = I ×ˢ B := by rw [← Set.prod_union, hCD]
  have hd : Disjoint (I ×ˢ C) (I ×ˢ D) :=
    Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp hdis hp.2 hq.2
  have hj := setIntegral_union hd (measurableSet_Ioc.prod hD)
    ((hiω t).mono_set (Set.prod_mono le_rfl hCs))
    ((hiω t).mono_set (Set.prod_mono le_rfl hDs))
  rw [hu] at hj
  change ((∫ z in Icc (0 : ℝ) (t : ℝ) ×ˢ B,z.2 ∂(N.N ω)) -
    (t : ℝ) * (∫ x in B,x ∂ν)) -
    ((∫ z in Icc (0 : ℝ) (t : ℝ) ×ˢ C,z.2 ∂(N.N ω)) -
    (t : ℝ) * (∫ x in C,x ∂ν)) = _
  rw [Kyprianou.Ch04.zeroTimeRestrictionIccIocV1 _ hz,
    Kyprianou.Ch04.zeroTimeRestrictionIccIocV1 _ hz, hj, hsplit]
  ring
