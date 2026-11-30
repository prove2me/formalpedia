-- Prove2me | solution 1 for Kyprianou.Ch05.markedClockRectangleEvalGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:50.730735+00:00
-- url     : https://prove2.me/submissions/f7805f57-ffc4-4e4e-9b2e-e9d1ce3054c5

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Generic mark-space extension: markedClockRectangleEval. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance))
    (hM : ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
      (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P))
    (D : Set NNReal) (hD : MeasurableSet D)
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hDC : MeasurableSet[F.predictable.prod inferInstance] ((D ×ˢ A) ×ˢ C)) :
    M ((D ×ˢ A) ×ˢ C) =
      ∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P := by
  classical
  let S : Set ((NNReal × Omega) × E) := (D ×ˢ A) ×ˢ C
  let U : Set (Real × E) := Set.Icc (0 : Real) (t : Real) ×ˢ B
  let V : Set (Real × E) :=
    (Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)
  let g : ((NNReal × Omega) × E) → ENNReal := S.indicator 1
  have hg : Measurable[F.predictable.prod inferInstance] g :=
    measurable_const.indicator hDC
  have hI : (∫⁻ p, g p ∂M) = M S := lintegral_indicator_one hDC
  have hU : MeasurableSet U := measurableSet_Icc.prod hB
  have hV : MeasurableSet V :=
    (measurableSet_Icc.inter (hD.preimage continuous_real_toNNReal.measurable)).prod
      (hB.inter hC)
  have hVU : V ⊆ U := fun _ hz => ⟨hz.1.1, hz.2.1⟩
  change M S = _
  rw [← hI, hM g hg]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A
  · have he : Set.EqOn (fun z : Real × E => g ((z.1.toNNReal, w), z.2))
        (V.indicator (1 : (Real × E) → ENNReal)) U := by
      intro z hz
      have hz1 : z.1 ∈ Set.Icc (0 : Real) (t : Real) := hz.1
      have hz2 : z.2 ∈ B := hz.2
      simp [g, S, V, Set.indicator, hw, hz1, hz2]
    rw [setLIntegral_congr_fun hU he, lintegral_indicator_one hV,
      Measure.restrict_apply hV, Set.inter_eq_left.mpr hVU]
    simp [Set.indicator_of_mem hw, V]
  · have he : (fun z : Real × E => g ((z.1.toNNReal, w), z.2)) =
        fun _ => (0 : ENNReal) := by
      funext z
      simp [g, S, Set.indicator, hw]
    rw [he]
    simp [Set.indicator_of_notMem hw]
