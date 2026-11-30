-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.compoundPoissonDriverIsRealLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:31:39.518599+00:00
-- url     : https://prove2.me/submissions/c96e4dac-d8f1-4a69-8178-c0b1df18417f

import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Theorems.hex_fe.hex_02.Thm_Kyprianou_Ch01_aggregateClaims_hasIndependentIncrements
import Theorems.hex_40.hex_b5.Thm_Kyprianou_Ch01_compoundPoissonOfMeasurableSequences
import Theorems.hex_74.hex_d4.Thm_ProbabilityTheory_compoundPoisson_ae_isCadlag
import Theorems.hex_9c.hex_0e.Thm_isCadlag_comp_nnrealCoe
import Theorems.hex_fe.hex_4c.Thm_AvramDividend_Classical_avram_a06_compoundPoissonStartsZeroAE_public
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A positive-rate compound Poisson driver defines a Chapter 6 Lévy process. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Omega → Real)
    (hr : 0 < r) (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P) :
    IsRealLevyProcess P (fun t w => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) := by
  let V : NNReal → Omega → Real := fun t w => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w
  have hd' : ProbabilityTheory.IsCompoundPoissonDriver tau Y r F P :=
    ⟨hd.measurable_interarrival,hd.measurable_mark,hd.indep,hd.law_interarrival,hd.law_mark⟩
  have hV (t : NNReal) : Measurable (V t) :=
    (Kyprianou.Ch01.compoundPoissonOfMeasurableSequences tau Y
      hd.measurable_interarrival hd.measurable_mark).comp (measurable_id.prodMk measurable_const)
  refine ⟨hV,?_,?_,?_,?_⟩
  · exact AvramDividend.Classical.avram_a06_compoundPoissonStartsZeroAE_public hd hr 0
  · intro s t
    have h := Kyprianou.Ch01.riskSurplus_increment_stationary P tau Y r hr F hd' 0 s (s+t)
      (le_add_of_nonneg_right bot_le)
    have he (u : NNReal) (w : Omega) :
        Kyprianou.Ch01.riskSurplus tau Y 0 0 u w = -V u w := by
      simp [Kyprianou.Ch01.riskSurplus,Kyprianou.Ch01.aggregateClaims,V]
      rfl
    simp only [he, add_tsub_cancel_left] at h
    rw [show Kyprianou.Ch01.riskSurplus tau Y 0 0 t = (fun w => -V t w) from funext (he t)] at h
    have hm₁ : Measurable (fun w => -V (s+t) w - -V s w) := (hV _).neg.sub (hV _).neg
    have hm₂ : Measurable (fun w => -V t w) := (hV t).neg
    have hh := congrArg (fun m : Measure Real => m.map Neg.neg) h
    rw [Measure.map_map measurable_neg hm₁, Measure.map_map measurable_neg hm₂] at hh
    have hL : Neg.neg ∘ (fun w => -V (s+t) w - -V s w) =
        fun w => V (s+t) w - V s w := by
      funext w
      simp only [Function.comp_apply]
      ring
    have hR : Neg.neg ∘ (fun w => -V t w) = V t := by
      funext w
      exact neg_neg _
    rw [hL,hR] at hh
    exact hh
  · intro n times ht A hA
    have hi := Kyprianou.Ch01.aggregateClaims_hasIndependentIncrements P tau Y r hr F hd' n times
      ht.monotone
    have hi' : iIndepFun (fun i : Fin n => fun w => V (times i.succ) w -
        V (times i.castSucc) w) P := hi
    have hh := hi'.measure_inter_preimage_eq_mul Finset.univ
      (sets := A) (fun i _ => hA i)
    have hs : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => V (times i.succ) w - V (times i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i : Fin n, V (times i.succ) w - V (times i.castSucc) w ∈ A i} := by
      ext w
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage, mem_ofPred_eq]
    rw [hs] at hh
    exact hh
  · have hc := ProbabilityTheory.compoundPoisson_ae_isCadlag (b := 0) hd' hr
    filter_upwards [hc] with w hw
    have h := isCadlag_comp_nnrealCoe hw
    intro t
    exact ⟨(h t).1,Or.inr (h t).2⟩
