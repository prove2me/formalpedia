-- Prove2me | solution 1 for Noba2021.Bridges.abstractRealPoissonRandomMeasureAdapter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:56.547599+00:00
-- url     : https://prove2.me/submissions/c49dce72-a738-47f4-88d6-8e578f028967

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_ee.hex_b9.Thm_Kyprianou_poissonRestrictionAndIndependenceGenericCh02V9
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : Ω → Measure (ℝ × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      (LevyStochCalc.Poisson.referenceIntensity ν) N) :
    ∃ K : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P ν, K.N=N := by
  let m := LevyStochCalc.Poisson.referenceIntensity ν
  letI : SigmaFinite m := by unfold m LevyStochCalc.Poisson.referenceIntensity; infer_instance
  obtain ⟨hmeas,hinteger,hpois,hinf,hind⟩ := hN.1
  let K : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P ν :=
    { N := N
      measurable_eval := fun hA => hmeas _ hA
      integer_valued := fun hA hF => hinteger _ hA (lt_top_iff_ne_top.mpr hF)
      infinite_at_infinite_intensity := fun hA hF => hinf _ hA hF
      poisson_law := fun hA hF => hpois _ hA (lt_top_iff_ne_top.mpr hF)
      independent_disjoint := hind
      joint_past_future_independent := by
        intro s t _hst hst B hB _hF
        let A : Set (ℝ×ℝ) := Iic s ×ˢ univ
        let D : Set (ℝ×ℝ) := Ioc s t ×ˢ B
        have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
        have hD : MeasurableSet D := measurableSet_Ioc.prod hB
        have hAD : Disjoint A D := Set.disjoint_left.mpr
          (fun p hp h' => (not_lt_of_ge hp.1) h'.1.1)
        have h := (Kyprianou.poissonRestrictionAndIndependenceGenericCh02V9 P m N hN).2 A D hA hD hAD
        exact indep_of_indep_of_le_right h (le_iSup_of_le D (le_iSup_of_le ⟨Subset.rfl,hD⟩ le_rfl)) }
  exact ⟨K,rfl⟩
