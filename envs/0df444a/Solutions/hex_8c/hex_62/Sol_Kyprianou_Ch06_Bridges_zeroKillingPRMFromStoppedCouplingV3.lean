-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.zeroKillingPRMFromStoppedCouplingV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:45:20.395552+00:00
-- url     : https://prove2.me/submissions/b8d9172c-2dba-4ae8-9f6e-6cadeeb5db1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_8a.hex_d7.Thm_stoppedCouplingConfigLawWithProbability
import Theorems.hex_f9.hex_ea.Thm_abstractPRMCh02V8_of_same_random_measure_law
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hConfig : Measurable config) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (n : Measure ExcursionMarkV2)
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hQ : IsProbabilityMeasure Q)
    (hPRM : @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8
      (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))
      (NNReal × ExcursionMarkV2) inferInstance inferInstance Q hQ
      ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
      (fun z => z.1))
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q)
    (hq : q = 0) :
    ∃ N : Omega → Measure (NNReal × ExcursionMarkV2),
      (∀ᵐ w ∂P, N w = config w) ∧
      Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
        ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N := by
  -- At q=0, survival probability is 1 for every s.
  have hSurv0 : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = 1 := by
    intro s
    rw [hSurv s, hq]
    simp [Real.exp_zero]
  -- hMap is an equality of pushforward measures, so the map
  -- (fun w => (life w, term w, config w)) is AEMeasurable w.r.t. P.
  -- Hence life is AEMeasurable w.r.t. P.
  -- For each n : ℕ, P(life > (n : NNReal)) = 1 by hSurv0.
  -- The countable intersection over n of {w | life w > n} has measure 1
  -- (countable intersection of full-measure sets), and is contained in
  -- {w | life w = ⊤} (since for WithTop NNReal, life w = ⊤ iff
  -- life w > n for all n).  Thus life = ⊤ P-a.e.
  -- The AEMeasurability from hMap gives measurability of the survival sets
  -- modulo null sets, sufficient for the AE conclusion.
  have hLifeTop : ∀ᵐ w ∂P, life w = ⊤ := by
    have hQne : Q ≠ 0 := by
      intro hzero
      have hmass : Q Set.univ = 1 := hQ.measure_univ
      rw [hzero] at hmass
      simp at hmass
    have hF : AEMeasurable (fun w => (life w, term w, config w)) P := by
      apply AEMeasurable.of_map_ne_zero
      rw [hMap]
      intro hzero
      have hQzero : Q = 0 :=
        (Measure.map_eq_zero_iff (measurable_snd.aemeasurable)).mp hzero
      exact hQne hQzero
    have hLifeAE : AEMeasurable life P := hF.fst
    have hfull : ∀ n : ℕ, P {w | ((n : NNReal) : WithTop NNReal) < life w} = 1 := by
      intro n
      exact hSurv0 (n : NNReal)
    have htail : ∀ n : ℕ, ∀ᵐ w ∂P,
        ((n : NNReal) : WithTop NNReal) < life w := by
      intro n
      have hnull : NullMeasurableSet
          {w | ((n : NNReal) : WithTop NNReal) < life w} P :=
        hLifeAE.nullMeasurableSet_preimage measurableSet_Ioi
      have hPuni : P Set.univ = 1 := by simp
      have hcompl : P
          ({w | ((n : NNReal) : WithTop NNReal) < life w}ᶜ) =
            P Set.univ - P {w | ((n : NNReal) : WithTop NNReal) < life w} :=
        measure_compl₀ hnull (by simp)
      have hcomp : P {w | ¬ ((n : NNReal) : WithTop NNReal) < life w} = 0 := by
        have hset : {w | ¬ ((n : NNReal) : WithTop NNReal) < life w} =
            {w | ((n : NNReal) : WithTop NNReal) < life w}ᶜ := by
          ext w
          simp
        rw [hset, hcompl, hPuni, hfull n]
        simp
      rw [ae_iff]
      exact hcomp
    filter_upwards [ae_all_iff.2 htail] with w hw
    by_contra hne
    cases h : life w with
    | top => exact hne h
    | coe a =>
      obtain ⟨n, hn⟩ := exists_nat_ge a
      have hbound : (a : WithTop NNReal) ≤ ((n : NNReal) : WithTop NNReal) := by
        exact_mod_cast hn
      have hlt := hw n
      rw [h] at hlt
      exact (not_lt_of_ge hbound) hlt

  have hLawEq : Measure.map config P = Measure.map (fun z => z.1) Q :=
    stoppedCouplingConfigLawWithProbability P life term config Q hQ hLifeTop hRestrict hMap
  refine ⟨config, ae_of_all _ (fun w => rfl), ?_⟩
  let : IsProbabilityMeasure Q := hQ
  exact abstractPRMCh02V8_of_same_random_measure_law
    P Q _ config (fun z => z.1) hConfig measurable_fst hLawEq hPRM
