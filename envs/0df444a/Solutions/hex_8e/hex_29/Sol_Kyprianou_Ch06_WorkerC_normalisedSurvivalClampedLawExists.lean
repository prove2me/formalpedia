-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.normalisedSurvivalClampedLawExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:42:27.74169+00:00
-- url     : https://prove2.me/submissions/2877b9d7-5663-45da-a6ab-5555b3db7fd8

import Theorems.hex_54.hex_89.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalProjectiveLaw
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A normalised projective law agrees with the entire bounded-horizon
coordinate law of the original process conditioned on survival. -/
private theorem boundedLaw {Omega E T : Type} [m : MeasurableSpace Omega]
    [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (Y : NNReal → Omega → E)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega E (F t) inferInstance (Y t))
    (hPos : ∀ t, P (S t) ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ S t) = P (D ∩ S s) * P (S (t-s)))
    (Q : Measure (NNReal → E)) [IsProbabilityMeasure Q]
    (hFinite : ∀ I : Finset NNReal, Q.map I.restrict =
      (P (S (I.sup id)))⁻¹ •
        (P.restrict (S (I.sup id))).map (fun w (i : I) => Y i w))
    (H : NNReal) (d : T → NNReal) (hd : ∀ i, d i ≤ H) :
    Q.map (fun z i => z (d i)) =
      ((P (S H))⁻¹ • P.restrict (S H)).map (fun w i => Y (d i) w) := by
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
  let V (J : Finset NNReal) : Omega → (J → E) := fun w i => Y i w
  have hV (J : Finset NNReal) :
      @Measurable Omega (J → E) (F (J.sup id)) inferInstance (V J) := by
    letI : MeasurableSpace Omega := F (J.sup id)
    change Measurable (V J)
    apply measurable_pi_lambda
    intro i
    exact (hY i).mono (hF (Finset.le_sup (f := id) i.property)) le_rfl
  have hVm (J : Finset NNReal) : Measurable (V J) :=
    (hV J).mono (hFm _) le_rfl
  have hAt (J : Finset NNReal) (hJ : J.sup id ≤ H) :
      Q.map J.restrict = (R H).map (V J) := by
    rw [hFinite]
    have he : (P (S (J.sup id)))⁻¹ • (P.restrict (S (J.sup id))).map (V J) =
        (R (J.sup id)).map (V J) := by
      change _ = ((P (S (J.sup id)))⁻¹ • P.restrict (S (J.sup id))).map (V J)
      rw [Measure.map_smul]
    rw [he]
    ext A hA
    rw [Measure.map_apply (hVm J) hA,Measure.map_apply (hVm J) hA]
    exact (hCons _ _ hJ _ (hV J hA)).symm
  let U : (NNReal → E) → (T → E) := fun z i => z (d i)
  let W : Omega → (T → E) := fun w i => Y (d i) w
  have hU : Measurable U := measurable_pi_lambda _ (fun i => measurable_pi_apply (d i))
  have hW : Measurable W := measurable_pi_lambda _ (fun i => (hY (d i)).mono (hFm _) le_rfl)
  letI := hR H
  let mu (I : Finset T) : Measure (I → E) := (R H).map (fun w i => W w i)
  letI (I : Finset T) : IsProbabilityMeasure (mu I) :=
    Measure.isProbabilityMeasure_map ((Finset.measurable_restrict I).comp hW).aemeasurable
  have hq : IsProjectiveLimit (α := fun _ : T => E) (Q.map U) mu := by
    intro I
    let J : Finset NNReal := I.image d
    have hJ : J.sup id ≤ H := by
      apply Finset.sup_le
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact hd i
    let g : (J → E) → (I → E) :=
      fun v i => v ⟨d i,Finset.mem_image_of_mem d i.property⟩
    have hg : Measurable g := by
      apply measurable_pi_lambda
      intro i
      exact measurable_pi_apply (⟨d i,Finset.mem_image_of_mem d i.property⟩ : J)
    rw [Measure.map_map (Finset.measurable_restrict _) hU]
    change Q.map (g ∘ J.restrict) = mu I
    rw [← Measure.map_map hg (Finset.measurable_restrict J), hAt J hJ,
      Measure.map_map hg (hVm J)]
    rfl
  have hr : IsProjectiveLimit (α := fun _ : T => E) ((R H).map W) mu := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) hW]
    rfl
  exact hq.unique hr

/-- Existence of a consistent law of the un-killed coordinates, with its full clamped-horizon laws. -/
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
      ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
        ((P (S H))⁻¹ • P.restrict (S H)).map (fun w t => Y (min t H) w) := by
  obtain ⟨Q,hQ,hFinite⟩ := Kyprianou.Ch06.WorkerC.normalisedSurvivalProjectiveLaw P F Y S hF hFm hY hPos hTail
  letI := hQ
  exact ⟨Q,hQ,fun H => boundedLaw P F Y S hF hFm hY hPos hTail Q hFinite H (fun t => min t H) (fun t => min_le_right t H)⟩
