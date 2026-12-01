-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.normalisedSurvivalBoundedPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:46:04.848763+00:00
-- url     : https://prove2.me/submissions/cacbbb1b-3da8-4cbc-be7c-c2523b8c46ae

import Mathlib
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega E T : Type} [m : MeasurableSpace Omega]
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
  have hYm : ∀ t, Measurable (Y t) := fun t => (hY t).mono (hFm t) le_rfl
  have hΦ : Measurable (fun (z : NNReal → E) (i : T) => z (d i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hΨ : Measurable (fun w (i : T) => Y (d i) w) := measurable_pi_lambda _ (fun i => hYm _)
  set ν := ((P (S H))⁻¹ • P.restrict (S H)).map (fun w i => Y (d i) w)
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν]
    rw [Measure.map_apply hΨ .univ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hPos H)))
      (measure_lt_top _ _)⟩
  have hlim : IsProjectiveLimit ν (fun J => ν.map J.restrict) := fun J => rfl
  refine (IsProjectiveLimit.unique ?_ hlim)
  intro J
  -- the finite set of times
  set I : Finset NNReal := J.image d with hI
  set s : NNReal := I.sup id with hs
  have hsH : s ≤ H := Finset.sup_le (fun i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi; exact hd j)
  have hdj : ∀ j ∈ J, d j ≤ s := fun j hj =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d hj)
  let g : (I → E) → (J → E) := fun x j => x ⟨d j, Finset.mem_image_of_mem d j.2⟩
  have hg : Measurable g := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  let ψ : Omega → (J → E) := fun w j => Y (d j) w
  have hψs : @Measurable Omega (J → E) (F s) inferInstance ψ :=
    @measurable_pi_lambda _ _ _ (F s) _ _ (fun j => (hY (d j)).mono (hF (hdj j j.2)) le_rfl)
  have hψ : Measurable ψ := hψs.mono (hFm s) le_rfl
  have h1 : (J.restrict ∘ fun (z : NNReal → E) (i : T) => z (d i)) = g ∘ I.restrict := by
    funext z j; rfl
  rw [Measure.map_map (Finset.measurable_restrict J) hΦ, h1,
    ← Measure.map_map hg (Finset.measurable_restrict I), hFinite I]
  simp only [ν]
  rw [Measure.map_map (Finset.measurable_restrict J) hΨ, Measure.map_smul, Measure.map_smul,
    Measure.map_map hg (measurable_pi_lambda _ (fun i => hYm _))]
  have h2 : (g ∘ fun w (i : I) => Y i w) = ψ := by funext w j; rfl
  have h3 : (J.restrict ∘ fun w (i : T) => Y (d i) w) = ψ := by funext w j; rfl
  rw [h2, h3]
  ext A hA
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hψ hA,
    Measure.restrict_apply (hψ hA)]
  have hD : @MeasurableSet Omega (F s) (ψ ⁻¹' A) := hψs hA
  rw [hTail s H hsH _ hD]
  have hSH : P (S H) = P (S s) * P (S (H - s)) := by
    have := hTail s H hsH univ (@MeasurableSet.univ _ (F s))
    simpa using this
  rw [hSH]
  have hc0 : P (S (H - s)) ≠ 0 := hPos _
  have hct : P (S (H - s)) ≠ ⊤ := measure_ne_top _ _
  have ha0 : P (S s) ≠ 0 := hPos _
  have hat : P (S s) ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  rw [show ∀ a b c e : ℝ≥0∞, a * b * (c * e) = a * c * (b * e) by intros; ring,
    ENNReal.inv_mul_cancel hc0 hct, mul_one]
