-- Prove2me | solution 1 for DaycareSiblings.rol_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:17:16.113005+00:00
-- url     : https://prove2.me/submissions/b4b76a18-c57d-4e04-97a9-9719fd0f83a3

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

open MeasureTheory ProbabilityTheory

namespace DaycareMomentAux

variable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}

lemma integrable_of_bdd (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable[mΩ] f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Pull-out property: for a bounded `𝒢`-measurable `h`, `∫ h · E[X | 𝒢] = ∫ h · X`. -/
lemma integral_mul_condExp (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h X : Ω → ℝ}
    (hh : Measurable[𝒢] h) (C : ℝ) (hC : ∀ ω, |h ω| ≤ C) (hX : Integrable X P) :
    ∫ ω, h ω * (P[X | 𝒢]) ω ∂P = ∫ ω, h ω * X ω ∂P := by
  have hint : Integrable (h * X) P :=
    hX.bdd_mul (c := C) (hh.mono h𝒢 le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have h1 : ∫ ω, h ω * (P[X | 𝒢]) ω ∂P = ∫ ω, (P[h * X | 𝒢]) ω ∂P := by
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hh.stronglyMeasurable hint hX] with ω hω
    rw [hω]
    rfl
  rw [h1, integral_condExp h𝒢]
  rfl

lemma abs_indicator_le (A : Set Ω) (ω : Ω) : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Lower moment: if `B ⊆ A` up to a null set then `∫ h (E[1_A|𝒢] − 1_B) ≥ 0`. -/
lemma moment_lower (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h : Ω → ℝ}
    (hh : Measurable[𝒢] h) (hnn : ∀ ω, 0 ≤ h ω) (C : ℝ) (hC : ∀ ω, h ω ≤ C)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B) (hBA : P (B \ A) = 0) :
    0 ≤ ∫ ω, h ω * ((P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω -
      B.indicator (fun _ => (1 : ℝ)) ω) ∂P := by
  have hC' : ∀ ω, |h ω| ≤ C := fun ω => by rw [abs_of_nonneg (hnn ω)]; exact hC ω
  have hhm : Measurable[mΩ] h := hh.mono h𝒢 le_rfl
  have iA : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    integrable_of_bdd P ((measurable_const).indicator hA) 1 (abs_indicator_le A)
  have iB : Integrable (fun ω => h ω * B.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_of_bdd P ((measurable_const).indicator hB) 1 (abs_indicator_le B)).bdd_mul
      (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  have iE : Integrable (fun ω => h ω * (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) P :=
    integrable_condExp.bdd_mul (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  have iA' : Integrable (fun ω => h ω * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    iA.bdd_mul (c := C) hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω)
  simp_rw [mul_sub]
  rw [integral_sub iE iB, integral_mul_condExp h𝒢 P hh C hC' iA, ← integral_sub iA' iB]
  apply integral_nonneg_of_ae
  have hae : ∀ᵐ ω ∂P, ω ∉ B \ A := measure_eq_zero_iff_ae_notMem.1 hBA
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, ← mul_sub]
  apply mul_nonneg (hnn ω)
  by_cases hb : ω ∈ B
  · have ha : ω ∈ A := by by_contra ha; exact hω ⟨hb, ha⟩
    simp [ha, hb]
  · by_cases ha : ω ∈ A <;> simp [ha, hb]

/-- Upper moment: if `A ∩ B` is null then `∫ h (1 − 1_B − E[1_A|𝒢]) ≥ 0`. -/
lemma moment_upper (h𝒢 : 𝒢 ≤ mΩ) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {h : Ω → ℝ}
    (hh : Measurable[𝒢] h) (hnn : ∀ ω, 0 ≤ h ω) (C : ℝ) (hC : ∀ ω, h ω ≤ C)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B) (hAB : P (A ∩ B) = 0) :
    0 ≤ ∫ ω, h ω * (1 - B.indicator (fun _ => (1 : ℝ)) ω -
      (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) ∂P := by
  have hC' : ∀ ω, |h ω| ≤ C := fun ω => by rw [abs_of_nonneg (hnn ω)]; exact hC ω
  have hhm : Measurable[mΩ] h := hh.mono h𝒢 le_rfl
  have bnd : ∀ᵐ ω ∂P, ‖h ω‖ ≤ C :=
    Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC' ω
  have iA : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    integrable_of_bdd P ((measurable_const).indicator hA) 1 (abs_indicator_le A)
  have i1B : Integrable (fun ω => 1 - B.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const 1).sub
      (integrable_of_bdd P ((measurable_const).indicator hB) 1 (abs_indicator_le B))
  have iB : Integrable (fun ω => h ω * (1 - B.indicator (fun _ => (1 : ℝ)) ω)) P :=
    i1B.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  have iE : Integrable (fun ω => h ω * (P[A.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) P :=
    integrable_condExp.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  have iA' : Integrable (fun ω => h ω * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    iA.bdd_mul (c := C) hhm.aestronglyMeasurable bnd
  simp_rw [mul_sub (h _) (1 - _) _]
  rw [integral_sub iB iE, integral_mul_condExp h𝒢 P hh C hC' iA, ← integral_sub iB iA']
  apply integral_nonneg_of_ae
  have hae : ∀ᵐ ω ∂P, ω ∉ A ∩ B := measure_eq_zero_iff_ae_notMem.1 hAB
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, ← mul_sub]
  apply mul_nonneg (hnn ω)
  by_cases hb : ω ∈ B
  · have ha : ω ∉ A := fun ha => hω ⟨ha, hb⟩
    simp [ha, hb]
  · by_cases ha : ω ∈ A <;> simp [ha, hb]

end DaycareMomentAux
open DaycareSiblings

lemma rankedAbove_mem_left {D : Type*} {L : List D} {d d' : D} (h : RankedAbove L d d') : d ∈ L := by
  obtain ⟨i, j, _, hi, _⟩ := h
  exact List.mem_of_getElem? hi

lemma rankedAbove_mem_right {D : Type*} {L : List D} {d d' : D} (h : RankedAbove L d d') : d' ∈ L := by
  obtain ⟨i, j, _, _, hj⟩ := h
  exact List.mem_of_getElem? hj

lemma rankedAbove_ne {D : Type*} {L : List D} (hL : L.Nodup) {d d' : D} (h : RankedAbove L d d') :
    d ≠ d' := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  rintro rfl
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi', hi⟩ := hi
  obtain ⟨hj', hj⟩ := hj
  have := (List.Nodup.getElem_inj_iff hL).1 (hi.trans hj.symm)
  omega

open DaycareSiblings DaycareMomentAux

theorem solution {Ω D ι : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (licensed : Set D)
    (w₁ w₂ : Ω → D → ℝ) (hw₁ : ∀ d, Measurable (fun ω => w₁ ω d))
    (hw₂ : ∀ d, Measurable (fun ω => w₂ ω d))
    (L₁ L₂ : Ω → List D)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA3 : ∀ ω, Assumption3 (w₁ ω) (L₁ ω) ∧ Assumption3 (w₂ ω) (L₂ ω))
    (d d' : D)
    (h : Ω → ι → ℝ) (hhmeas : ∀ i, Measurable[𝒢] (fun ω => h ω i))
    (hhnonneg : ∀ ω i, 0 ≤ h ω i) (hhbdd : ∀ i, ∃ C : ℝ, ∀ ω, h ω i ≤ C) :
    (∀ i, 0 ≤ ∫ ω, h ω i *
      ((P[Set.indicator {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} (fun _ => (1 : ℝ)) | 𝒢]) ω -
        Set.indicator {ω | RankedAbove (L₁ ω) d d' ∧ RankedAbove (L₂ ω) d d'}
          (fun _ => (1 : ℝ)) ω) ∂P) ∧
    ((d ≠ d' → d ∈ licensed → d' ∈ licensed →
        P {ω | w₁ ω d = w₁ ω d' ∧ w₂ ω d' ≤ w₂ ω d} = 0 ∧
        P {ω | w₂ ω d = w₂ ω d' ∧ w₁ ω d' ≤ w₁ ω d} = 0) →
      ∀ i, 0 ≤ ∫ ω, h ω i *
        (1 - Set.indicator {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d}
              (fun _ => (1 : ℝ)) ω -
          (P[Set.indicator {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} (fun _ => (1 : ℝ)) | 𝒢]) ω)
        ∂P) := by
  set A := {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} with hAdef
  have hAm : MeasurableSet A :=
    (measurableSet_le (hw₁ d') (hw₁ d)).inter (measurableSet_le (hw₂ d') (hw₂ d))
  have hRm : ∀ a b : D, MeasurableSet {ω | RankedAbove (L₁ ω) a b ∧ RankedAbove (L₂ ω) a b} := by
    intro a b
    have h1 : MeasurableSet (L₁ ⁻¹' {L | RankedAbove L a b}) := hL₁ MeasurableSpace.measurableSet_top
    have h2 : MeasurableSet (L₂ ⁻¹' {L | RankedAbove L a b}) := hL₂ MeasurableSpace.measurableSet_top
    exact h1.inter h2
  have hBm : MeasurableSet {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d} := by
    have h1 : MeasurableSet (L₁ ⁻¹' {L | RankedAbove L d' d}) := hL₁ MeasurableSpace.measurableSet_top
    have h2 : MeasurableSet (L₂ ⁻¹' {L | RankedAbove L d' d}) := hL₂ MeasurableSpace.measurableSet_top
    exact h1.union h2
  refine ⟨fun i => ?_, fun hnull i => ?_⟩
  · obtain ⟨C, hC⟩ := hhbdd i
    apply moment_lower le_rfl P (hhmeas i) (fun ω => hhnonneg ω i) C hC hAm (hRm d d')
    apply measure_mono_null _ measure_empty
    intro ω ⟨hB, hA⟩
    exact hA ⟨(hA3 ω).1 d d' hB.1, (hA3 ω).2 d d' hB.2⟩
  · obtain ⟨C, hC⟩ := hhbdd i
    apply moment_upper le_rfl P (hhmeas i) (fun ω => hhnonneg ω i) C hC hAm hBm
    by_cases hpre : d ≠ d' ∧ d ∈ licensed ∧ d' ∈ licensed
    · obtain ⟨n1, n2⟩ := hnull hpre.1 hpre.2.1 hpre.2.2
      apply measure_mono_null _ (measure_union_null n1 n2)
      rintro ω ⟨⟨ha1, ha2⟩, hb | hb⟩
      · left
        exact ⟨le_antisymm ((hA3 ω).1 d' d hb) ha1, ha2⟩
      · right
        exact ⟨le_antisymm ((hA3 ω).2 d' d hb) ha2, ha1⟩
    · apply measure_mono_null _ measure_empty
      rintro ω ⟨_, hb⟩
      apply hpre
      rcases hb with hb | hb
      · exact ⟨(rankedAbove_ne (hROL ω).1.1 hb).symm, (hROL ω).1.2.1 _ (rankedAbove_mem_right hb),
          (hROL ω).1.2.1 _ (rankedAbove_mem_left hb)⟩
      · exact ⟨(rankedAbove_ne (hROL ω).2.1 hb).symm, (hROL ω).2.2.1 _ (rankedAbove_mem_right hb),
          (hROL ω).2.2.1 _ (rankedAbove_mem_left hb)⟩
