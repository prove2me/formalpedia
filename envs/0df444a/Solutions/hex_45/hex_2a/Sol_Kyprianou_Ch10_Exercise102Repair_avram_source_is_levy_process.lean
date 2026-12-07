-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:45:15.960103+00:00
-- url     : https://prove2.me/submissions/1147fcdd-933b-41cc-a68b-75a67f2bbcaa

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F) :
    ProbabilityTheory.IsLevyProcess L.X P := by
  let _ : IsProbabilityMeasure P := L.isProbability
  refine ⟨funext L.X_zero, ?_, ?_, ?_⟩
  · intro n ts hts
    let G := fun (k : Fin n) (w : Ω) => L.X (ts k.succ) w - L.X (ts k.castSucc) w
    change iIndepFun G P
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
    intro S U hU
    revert hU
    induction S using Finset.induction_on_max with
    | empty =>
        intro _
        simp
    | insert j S hmax ih =>
        intro hU
        have hj : j ∉ S := fun h => (hmax j h).false
        have hS := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi))
        let H := ⋂ i ∈ S, G i ⁻¹' U i
        have hC : MeasurableSet[MeasurableSpace.comap (G j) (inferInstance : MeasurableSpace ℝ)] (G j ⁻¹' U j) :=
          ⟨U j, hU j (Finset.mem_insert_self j S), rfl⟩
        have hH : MeasurableSet[F (ts j.castSucc)] H := by
          apply S.measurableSet_biInter
          intro i hi
          have his : ts i.succ ≤ ts j.castSucc := hts (Fin.succ_le_castSucc_iff.2 (hmax i hi))
          have hic : ts i.castSucc ≤ ts j.castSucc := (hts (Fin.castSucc_le_succ i)).trans his
          have hM : Measurable[F (ts j.castSucc)] (G i) :=
            ((L.adapted (ts i.succ)).mono (F.mono his) le_rfl).sub
              ((L.adapted (ts i.castSucc)).mono (F.mono hic) le_rfl)
          exact hM (hU i (Finset.mem_insert_of_mem hi))
        have hI : Indep (MeasurableSpace.comap (G j) (inferInstance : MeasurableSpace ℝ)) (F (ts j.castSucc)) P :=
          L.indepIncrements (ts j.castSucc) (ts j.succ) (hts (Fin.castSucc_le_succ j))
        have hMul := (Indep_iff _ _ P).mp hI _ _ hC hH
        rw [Finset.set_biInter_insert, Finset.prod_insert hj]
        change P (G j ⁻¹' U j ∩ H) = _
        rw [hMul]
        exact congrArg (fun z => P (G j ⁻¹' U j) * z) hS
  · intro s h
    change IdentDistrib (fun w => L.X (s+h) w - L.X s w) (fun w => L.X h w - L.X 0 w) P P
    simpa only [add_tsub_cancel_left, L.X_zero, sub_zero] using
      L.stationaryIncrements s (s+h) (le_add_of_nonneg_right (zero_le : 0 ≤ h))
  · exact Eventually.of_forall fun w t => ⟨L.rightCont w t, by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht|ht
      · subst t
        refine ⟨0, ?_⟩
        have hIio : Iio (0 : ℝ≥0) = ∅ := Set.Iio_eq_empty_iff.mpr isMin_bot
        rw [hIio, nhdsWithin_empty]
        exact tendsto_bot
      · exact L.leftLim w t ht⟩
