-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:48:23.641978+00:00
-- url     : https://prove2.me/submissions/cf724307-a166-4f88-9367-5fd7619e5e5b

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Nonpositive Lévy marginals force nonincreasing paths. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hNonpos : ∀ t : NNReal, P {w | 0 < X t w} = 0) :
    ∀ᵐ w ∂P, Antitone (fun t => X t w) := by
  have hrat (q r : ℚ≥0) : ∀ᵐ w ∂P,
      (q : NNReal) ≤ (r : NNReal) → X (r : NNReal) w ≤ X (q : NNReal) w := by
    by_cases hqr : (q : NNReal) ≤ (r : NNReal)
    · have h := hIndependent (q : NNReal) 1
        (fun _ => (r : NNReal)-(q : NNReal)) (fun _ => Ioi 0) univ
        (fun _ => measurableSet_Ioi) (@MeasurableSet.univ Omega (F (q : NNReal)))
      have htime : (q : NNReal)+((r : NNReal)-(q : NNReal)) = (r : NNReal) :=
        add_tsub_cancel_of_le hqr
      simp only [mem_univ,true_and,Fin.forall_fin_one,mem_Ioi,measure_univ,one_mul,htime] at h
      rw [hNonpos] at h
      rw [ae_iff]
      have he : {w | ¬ ((q : NNReal) ≤ (r : NNReal) → X (r : NNReal) w ≤ X (q : NNReal) w)} =
          {w | 0 < X (r : NNReal) w-X (q : NNReal) w} := by
        ext w
        simp only [mem_setOf_eq,hqr,true_implies,not_le,sub_pos]
      rw [he]
      exact h
    · exact ae_of_all P (fun _ hh => (hqr hh).elim)
  have hall : ∀ᵐ w ∂P, ∀ q r : ℚ≥0,
      (q : NNReal) ≤ (r : NNReal) → X (r : NNReal) w ≤ X (q : NNReal) w :=
    ae_all_iff.mpr (fun q => ae_all_iff.mpr (hrat q))
  filter_upwards [hall,hX.2.2.2.2] with w hw hc
  intro a b hab
  by_contra! hbad
  have hab' : a < b := lt_of_le_of_ne hab (fun h => by rw [h] at hbad; exact (lt_irrefl _) hbad)
  let m : Real := (X a w + X b w)/2
  obtain ⟨q,haq,hqb,hq⟩ :=
    AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
      (fun u => m-X u w) a b hab' (by dsimp [m]; linarith)
      (continuousWithinAt_const.sub (hc a).1)
  obtain ⟨r,hbr,_,hr⟩ :=
    AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
      (fun u => X u w-m) b (b+1) (by simp) (by dsimp [m]; linarith)
      ((hc b).1.sub continuousWithinAt_const)
  have hle := hw q r (hqb.le.trans hbr.le)
  linarith
