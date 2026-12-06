-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceModelRealLevyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:08:46.018883+00:00
-- url     : https://prove2.me/submissions/b755bfb5-9dfe-4b69-bcdf-d1a32530afb7

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators
open Kyprianou.Ch09.B1

/-- The Chapter 9 genuine source model supplies the complete real Lévy
law interface used by the established Chapters 6 and 7 fluctuation proofs. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  have hMeas (t : ℝ≥0) : Measurable[F t] (X t) := by
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    have hNat : MeasurableSpace.comap (X t) inferInstance ≤ PerfCorrMSQ.natFiltr X t := by
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup₂_of_le t le_rfl le_rfl
    exact hNat.trans le_sup_left
  refine ⟨fun t => (hMeas t).mono (F.le t) le_rfl,
    ae_of_all _ (fun w => congrFun hX.1.start_zero w), ?_, ?_, ?_⟩
  · intro s t
    have h := (hX.1.stationary_increments s t).map_eq
    change Measure.map (fun w => X (s+t) w - X s w) P =
      Measure.map (fun w => X t w - X 0 w) P at h
    have hz : (fun w => X t w - X 0 w) = X t := by
      funext w
      rw [hX.1.start_zero]
      exact sub_zero _
    rwa [hz] at h
  · intro n t ht A hA
    have h := (hX.1.indep_increments n t ht.monotone).measure_inter_preimage_eq_mul
      Finset.univ (sets := A) (fun i _ => hA i)
    have hE : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => X (t i.succ) w - X (t i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i, X (t i.succ) w - X (t i.castSucc) w ∈ A i} := by
      ext w
      simp
    rw [hE] at h
    exact h
  · exact hX.1.cadlag_ae.mono fun _ h t => ⟨(h t).1, Or.inr (h t).2⟩
