-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.stoppedTimeDeficitAndFuturePathProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:50.98896+00:00
-- url     : https://prove2.me/submissions/7b79d841-011a-442c-bc51-a16632e9530e

import Theorems.hex_e7.hex_1b.Thm_Kyprianou_Ch08_StageB_stoppedObservableAndFuturePathProduct
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch03
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- For a progressively measurable Lévy process, the actual finite
    stopping time and observed deficit jointly have product law with
    the full future increment path, on the finite stopping event. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hProg : IsStronglyProgressive F X) :
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w + t) w - X (r w) w
    μ.map (fun w => ((r w,-X (r w) w),Y w)) =
      (μ.map (fun w => (r w,-X (r w) w))).prod (P.map (fun w t => X t w)) := by
  classical
  intro r μ Y
  let H : Ω → ℝ≥0 × ℝ := fun w => (r w,-stoppedValue X τ w)
  let K : Ω → ℝ≥0 × ℝ := fun w => (r w,-X (r w) w)
  have hH : Measurable[hτ.measurableSpace] H :=
    (hτ.measurable.untopD 0).prodMk (measurable_stoppedValue hProg hτ).neg
  have hHm : Measurable H := hH.mono hτ.measurableSpace_le le_rfl
  have hI (B : Set (ℝ≥0 × ℝ)) (hB : MeasurableSet B) (s : ℝ≥0) :
      MeasurableSet[F s] (H ⁻¹' B ∩ {w | τ w ≤ (s : WithTop ℝ≥0)}) :=
    (hH hB).2 s
  have hLaw := Kyprianou.Ch08.StageB.stoppedObservableAndFuturePathProduct
    P F X hX hNat hJoint τ hτ H hHm hI
  have hFin : ∀ᵐ w ∂μ, τ w ≠ ⊤ :=
    self_mem_ae_restrict (((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ.measurable').compl)
  have hEq : H =ᵐ[μ] K := by
    filter_upwards [hFin] with w hw
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    dsimp [H,K,r,stoppedValue]
    rw [← ht]
    rfl
  have hJoin : (fun w => (H w,Y w)) =ᵐ[μ] (fun w => (K w,Y w)) :=
    hEq.mono fun w hw => by
      change (H w,Y w) = (K w,Y w)
      rw [hw]
  change μ.map (fun w => (K w,Y w)) = (μ.map K).prod (P.map (fun w t => X t w))
  rw [← Measure.map_congr hJoin, ← Measure.map_congr hEq]
  exact hLaw
