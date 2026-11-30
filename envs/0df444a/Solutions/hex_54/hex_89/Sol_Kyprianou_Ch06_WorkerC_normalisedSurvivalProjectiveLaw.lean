-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.normalisedSurvivalProjectiveLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:51:19.345523+00:00
-- url     : https://prove2.me/submissions/d6777abe-b9e0-41e0-bf5b-d86d390126ff

import Theorems.hex_33.hex_58.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.MetricSpace.Polish
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Consistent survival-conditioned finite-dimensional laws extend to a
probability law on the coordinate product. Path regularisation is separate. -/
theorem solution {Omega E : Type} [m : MeasurableSpace Omega]
    [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (Y : NNReal → Omega → E)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega E (F t) inferInstance (Y t))
    (hPos : ∀ t, P (S t) ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ S t) = P (D ∩ S s) * P (S (t-s))) :
    ∃ Q : Measure (NNReal → E), IsProbabilityMeasure Q ∧
      ∀ I : Finset NNReal,
      Q.map I.restrict =
        (P (S (I.sup id)))⁻¹ •
          (P.restrict (S (I.sup id))).map (fun w (i : I) => Y i w) := by
  classical
  let R (t : NNReal) : Measure Omega := (P (S t))⁻¹ • P.restrict (S t)
  have hR (t : NNReal) : IsProbabilityMeasure (R t) := by
    constructor
    simp only [R,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hPos t) (measure_ne_top _ _)
  have hCons (s t : NNReal) (hst : s ≤ t) (D : Set Omega)
      (hD : @MeasurableSet Omega (F s) D) : R t D = R s D := by
    have hm := hFm s D hD
    have hu := hTail s t hst univ MeasurableSet.univ
    simp only [univ_inter] at hu
    simp only [R,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm]
    rw [hTail s t hst D hD,hu,
      ENNReal.mul_inv (Or.inl (hPos _)) (Or.inl (measure_ne_top _ _))]
    calc
      _ = (P (S s))⁻¹ * ((P (S (t-s)))⁻¹ * P (S (t-s))) * P (D ∩ S s) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (hPos _) (measure_ne_top _ _),mul_one]
  let V (I : Finset NNReal) : Omega → (I → E) := fun w i => Y i w
  have hV (I : Finset NNReal) : @Measurable Omega (I → E) (F (I.sup id)) inferInstance (V I) := by
    letI : MeasurableSpace Omega := F (I.sup id)
    change Measurable (V I)
    apply measurable_pi_lambda
    intro i
    exact (hY i).mono (hF (Finset.le_sup (f := id) i.property)) le_rfl
  have hVm (I : Finset NNReal) : Measurable (V I) :=
    (hV I).mono (hFm _) le_rfl
  let mu (I : Finset NNReal) : Measure (I → E) := (R (I.sup id)).map (V I)
  letI (I : Finset NNReal) : IsProbabilityMeasure (mu I) := by
    letI := hR (I.sup id)
    exact Measure.isProbabilityMeasure_map (hVm I).aemeasurable
  have hp : IsProjectiveMeasureFamily (α := fun _ : NNReal => E) mu := by
    intro I J hJI
    change (R (J.sup id)).map (V J) =
      ((R (I.sup id)).map (V I)).map ((Finset.restrict₂ (π := fun _ : NNReal => E) hJI : (I → E) → (J → E)))
    have hr : Measurable (Finset.restrict₂ (π := fun _ : NNReal => E) hJI) := by
      apply measurable_pi_lambda
      intro i
      exact measurable_pi_apply (⟨i.val,hJI i.property⟩ : I)
    rw [Measure.map_map hr (hVm I)]
    change (R (J.sup id)).map (V J) = (R (I.sup id)).map (V J)
    ext D hD
    rw [Measure.map_apply (hVm J) hD,Measure.map_apply (hVm J) hD]
    exact (hCons _ _ (Finset.sup_mono hJI) _ (hV J hD)).symm
  let Q := projectiveLimit (α := fun _ : NNReal => E) mu hp
  have hQ : IsProjectiveLimit (α := fun _ : NNReal => E) Q mu := isProjectiveLimit_projectiveLimit (α := fun _ : NNReal => E) hp
  refine ⟨Q,hQ.isProbabilityMeasure,?_⟩
  intro I
  rw [hQ I]
  change ((P (S (I.sup id)))⁻¹ • P.restrict (S (I.sup id))).map (V I) = _
  rw [Measure.map_smul]
