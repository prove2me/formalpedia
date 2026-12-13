-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weakContinuousPathNormBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:41.060424+00:00
-- url     : https://prove2.me/submissions/73905540-86ab-491e-9a5a-278c4a49ccf5

import Mathlib
import Theorems.hex_0a.hex_03.Thm_RefractedLevy2010_Bridges_weakClosedEventBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution {I : Type*} [MetricSpace I] [CompactSpace I]
    [MeasurableSpace C(I,ℝ)] [BorelSpace C(I,ℝ)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → C(I,ℝ)) (Y : Ω' → C(I,ℝ))
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P {ω | K ≤ ‖X n ω‖} ≤ ENNReal.ofReal η := by
  let B (n : ℕ) : Set C(I,ℝ) := {f | (n:ℝ) ≤ ‖f‖}
  let A (n : ℕ) := Y ⁻¹' B n
  have hB (n : ℕ) : IsClosed (B n) := isClosed_le continuous_const continuous_norm
  have hA (n : ℕ) : NullMeasurableSet (A n) Q :=
    hLaw.aemeasurable_limit.nullMeasurableSet_preimage (hB n).measurableSet
  have ha : Antitone A := by
    intro i j hij ω h
    exact (show (i:ℝ) ≤ j by exact_mod_cast hij).trans h
  have he : (⋂ n,A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω H
    obtain ⟨n,hn⟩ := exists_nat_gt ‖Y ω‖
    exact hn.not_ge (mem_iInter.mp H n)
  have h := tendsto_measure_iInter_atTop hA ha ⟨0,measure_ne_top Q _⟩
  rw [he,measure_empty] at h
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h).2 _ (ENNReal.ofReal_pos.mpr hη)).exists
  exact ⟨n,Nat.cast_nonneg _,RefractedLevy2010.Bridges.weakClosedEventBound P Q X Y hLaw
    (B n) (hB n) (ENNReal.ofReal η) hn⟩
