-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_predictable_bounded_exposure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:53:45.65248+00:00
-- url     : https://prove2.me/submissions/82087a3e-8fea-4f66-9d5a-8c411f7cb45d

import Theorems.hex_b7.hex_42.Thm_AvramDividend_Classical_avram_freshD_original_stopped_closedcap_fullnegative_kernel_predictable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x M : ℝ) (hM : 0 ≤ M) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) :
    let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
    MeasurableSet[𝓕.rightCont.predictable]
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
        0 ≤ Z p ∧ Z p ≤ M} := by
  let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
  let E := {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
        0 ≤ Z p ∧ Z p ≤ M}
  let w := fun u : ℝ => if u < 0 then (0 : ℝ) else 1
  let C := ENNReal.ofReal M
  let m := 𝓕.rightCont.predictable
  let y := -(M+1)
  have hy : y < 0 := by dsimp [y]; linarith
  have hw : ContinuousOn w (Ici 0) := continuous_const.continuousOn.congr
    (fun u hu => if_neg (not_lt_of_ge hu))
  have hstop : IsStoppingTime 𝓕.rightCont (fun _ : Ω => ((1 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const _ _
  have H := AvramDividend.Classical.avram_freshD_original_stopped_closedcap_fullnegative_kernel_predictable
    X x 0 le_rfl C w hw (fun u hu => if_pos hu) D hD 1 (fun _ => 1) hstop (by simp)
  let A := fun p : ℝ≥0 × Ω =>
    if 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
      0 ≤ Z p ∧ ENNReal.ofReal (Z p) ≤ C ∧ y < 0 then w (Z p+y)-w (Z p) else 0
  have hmA : Measurable[m] A := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := m
    have hu : Measurable (fun p : ℝ≥0 × Ω => (p,y)) := measurable_id.prodMk measurable_const
    have H' := H.comp hu
    simpa [A,Z,Function.comp_def] using H'
  have hE : E = A ⁻¹' ({-1} : Set ℝ) := by
    ext p
    have he : ENNReal.ofReal (Z p) ≤ C ↔ Z p ≤ M :=
      ENNReal.ofReal_le_ofReal_iff hM
    change p ∈ E ↔ A p=-1
    by_cases h : p ∈ E
    · have h' : 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
          0 ≤ Z p ∧ ENNReal.ofReal (Z p) ≤ C ∧ y < 0 :=
        ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,he.mpr h.2.2.2.2,hy⟩
      have hzp : Z p+y < 0 := by dsimp [y]; linarith [h.2.2.2.2]
      simp [A,h,h',w,hzp,not_lt_of_ge h.2.2.2.1]
    · have h' : ¬ (0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
          0 ≤ Z p ∧ ENNReal.ofReal (Z p) ≤ C ∧ y < 0) :=
        fun k => h ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,he.mp k.2.2.2.2.1⟩
      simp [A,h,h']
  change MeasurableSet[m] E
  rw [hE]
  exact hmA (measurableSet_singleton _)
