-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.survivalLifetimeRestrictedFactorisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:26:57.995989+00:00
-- url     : https://prove2.me/submissions/66705b38-691c-4e18-aa90-f4df70ed2a84

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The lifetime law beyond a horizon factors from every event in the
surviving past. Tail regeneration determines the entire restricted law. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (H : NNReal) (D : Set Omega) (hD : @MeasurableSet Omega (F H) D) :
    (P.restrict (D ∩ {w | H < T w})).map T =
      ((P {w | H < T w})⁻¹ * P (D ∩ {w | H < T w})) •
        (P.restrict {w | H < T w}).map T := by
  classical
  let S (t : NNReal) : Set Omega := {w | t < T w}
  let a := (P (S H))⁻¹ * P (D ∩ S H)
  let U := (P.restrict (D ∩ S H)).map T
  let V := a • (P.restrict (S H)).map T
  have hSm (t : NNReal) : MeasurableSet (S t) := measurableSet_lt measurable_const hT
  have hmass : a * P (S H) = P (D ∩ S H) := by
    dsimp [a]
    calc
      _ = ((P (S H))⁻¹ * P (S H)) * P (D ∩ S H) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (hPos H) (measure_ne_top _ _),one_mul]
  have hU : U univ = P (D ∩ S H) := by
    dsimp [U]
    rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have hV : V univ = P (D ∩ S H) := by
    dsimp [V]
    rw [Measure.map_apply hT MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,hmass]
  have he (t : NNReal) : U (Ioi t) = V (Ioi t) := by
    have hpre : T ⁻¹' Ioi t = S t := rfl
    change ((P.restrict (D ∩ S H)).map T) (Ioi t) =
      (a • (P.restrict (S H)).map T) (Ioi t)
    rw [Measure.map_apply hT measurableSet_Ioi,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hT measurableSet_Ioi,hpre,
      Measure.restrict_apply (hSm t),Measure.restrict_apply (hSm t)]
    by_cases ht : t ≤ H
    · have hsub : S H ⊆ S t := fun _ hw => lt_of_le_of_lt ht hw
      rw [inter_eq_right.mpr (inter_subset_right.trans hsub),inter_eq_right.mpr hsub,hmass]
    · have ht' : H ≤ t := le_of_lt (lt_of_not_ge ht)
      have hsub : S t ⊆ S H := fun _ hw => lt_of_le_of_lt ht' hw
      have hset : S t ∩ (D ∩ S H) = D ∩ S t := by
        ext w
        simp only [mem_inter_iff]
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hsub h.2⟩⟩
      rw [hset,inter_eq_left.mpr hsub,hTail H t ht' D hD]
      have htail := hTail H t ht' univ (@MeasurableSet.univ Omega (F H))
      simp only [univ_inter] at htail
      rw [htail,← mul_assoc,hmass]
  change U = V
  apply Measure.ext_of_Iic U V
  intro t
  have hcompl : (Ioi t : Set NNReal)ᶜ = Iic t := compl_Ioi
  rw [← hcompl,measure_compl measurableSet_Ioi (measure_ne_top U _),
    measure_compl measurableSet_Ioi (by rw [← he t]; exact measure_ne_top U _),he t,hU,hV]
