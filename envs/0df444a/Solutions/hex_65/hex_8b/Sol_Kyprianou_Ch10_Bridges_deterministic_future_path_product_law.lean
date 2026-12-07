-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.deterministic_future_path_product_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:01.848305+00:00
-- url     : https://prove2.me/submissions/48ccdd03-db4c-4b10-9faf-5678981f761b

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (L : SpectrallyNegativeLevy P F)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[F s] H) :
    Measure.map (fun w => (H w,fun u : ℝ≥0 => L.X (s+u) w - L.X s w)) P =
      (Measure.map H P).prod (Measure.map (fun w u => L.X u w) P) := by
  let V := fun w u => L.X (s+u) w - L.X s w
  let W := fun w u => L.X u w
  have hX (u : ℝ≥0) : Measurable (L.X u) := (L.adapted u).mono (F.le u) le_rfl
  have hV : Measurable V := measurable_pi_lambda V fun u => (hX (s+u)).sub (hX s)
  have hW : Measurable W := measurable_pi_lambda W hX
  have hHm : Measurable H := hH.mono (F.le s) le_rfl
  letI : IsFiniteMeasure (P.map (fun w => (H w,V w))) :=
    Measure.isFiniteMeasure_map P _
  change (P.map fun w => (H w,V w)) = (P.map H).prod (P.map W)
  apply Measure.ext_prod
  intro A B hA hB
  let C := H ⁻¹' A
  have hC : MeasurableSet[F s] C := hH hA
  let I := C.indicator (fun _ : Ω => (1 : ℝ))
  have hI : Measurable I := measurable_const.indicator (F.le s _ hC)
  have hStop (r : ℝ≥0) : MeasurableSet[F r] {w : Ω | (fun _ => s) w ≤ r} := by
    by_cases hr : s ≤ r
    · simp [hr]
    · simp [hr]
  have hHist (r : ℝ≥0) : MeasurableSet[F r] (C ∩ {w : Ω | (fun _ => s) w ≤ r}) := by
    by_cases hr : s ≤ r
    · have hm : MeasurableSet[F r] C := F.mono hr _ hC
      simpa only [hr,setOf_true,inter_univ] using hm
    · simp [hr]
  have h := levy_strongMarkov_shiftedPath_indep_stoppedEvent L (fun _ => s) hStop C hHist
  have hSet : I ⁻¹' ({1} : Set ℝ) = C := by
    ext w
    by_cases hw : w ∈ C <;> simp [I,hw]
  have hr := congrArg (fun μ : Measure (ℝ × (ℝ≥0 → ℝ)) => μ ({1} ×ˢ B)) h
  rw [Measure.map_apply (hI.prodMk hV) ((measurableSet_singleton _).prod hB),
    Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton _),
    Measure.map_apply hW hB,hSet] at hr
  rw [Measure.map_apply (hHm.prodMk hV) (hA.prod hB),
    Measure.prod_prod,Measure.map_apply hHm hA,Measure.map_apply hW hB]
  have hpre : (fun w => (H w,V w)) ⁻¹' (A ×ˢ B) =
      (fun w => (I w,V w)) ⁻¹' (({1} : Set ℝ) ×ˢ B) := by
    ext w
    change (H w ∈ A ∧ V w ∈ B) ↔ (I w ∈ ({1} : Set ℝ) ∧ V w ∈ B)
    exact and_congr_left fun _ => by change w ∈ C ↔ w ∈ I ⁻¹' ({1} : Set ℝ); rw [hSet]
  rw [hpre]
  exact hr
