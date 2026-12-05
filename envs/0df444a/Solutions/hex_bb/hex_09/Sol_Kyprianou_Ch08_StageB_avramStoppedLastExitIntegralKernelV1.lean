-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramStoppedLastExitIntegralKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:32:32.597753+00:00
-- url     : https://prove2.me/submissions/ade3e7cb-37c2-4cfb-ba57-f2f2c054f25c

import Theorems.hex_9a.hex_3d.Thm_Kyprianou_Ch08_StageB_avramStrictLowerPassageStoppingTimeV1
import Theorems.hex_d7.hex_0e.Thm_Kyprianou_Ch08_StageB_lowerStoppedCapFutureProductV1
import Theorems.hex_ec.hex_01.Thm_Kyprianou_Ch08_StageB_integral_jointKernel_of_productLawV1
import Theorems.hex_6a.hex_7a.Thm_Kyprianou_Ch08_StageB_integral_recTopCoe_eq_of_cappedIntegralsV1
import Theorems.hex_66.hex_e8.Thm_Kyprianou_Ch08_StageB_p2m810_measurable_last_exit_kernel
import Theorems.hex_00.hex_6d.Thm_AvramDividend_Classical_levy_rightCont_process
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q y : ℝ) (hq : 0 < q) (hy : 0 < y) :
    let τ := tauMinus (shifted A.X y) 0
    (∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
      discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y+A.X (t+s) w) ())) (τ w) ∂P) =
    ∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
      (∫ v, discountedAt q (lastExitShifted A.X (y+A.X t w) v) ∂P)) (τ w) ∂P := by
  intro τ
  obtain ⟨A',hA',_,_,_⟩ := AvramDividend.Classical.levy_rightCont_process A
  have hτ : MeasureTheory.IsStoppingTime F.rightCont τ := avramStrictLowerPassageStoppingTimeV1 A y hy.le
  obtain ⟨H,hHm,hHB,hHR⟩ := p2m810_measurable_last_exit_kernel q hq.le
  let K := fun (x : ℝ≥0 × ℝ) (f : ℝ≥0 → ℝ) =>
    Real.exp (-q*(x.1 : ℝ)) * H (x.2,f)
  let V : Ω → (ℝ≥0 → ℝ) := fun w t => A.X t w
  let S := fun (t : ℝ≥0) w => (t, y+A.X t w)
  let U := fun (t : ℝ≥0) w s => A.X (t+s) w-A.X t w
  have hKm : Measurable (Function.uncurry K) := by
    change Measurable (fun p : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) =>
      Real.exp (-q*(p.1.1 : ℝ)) * H (p.1.2,p.2))
    exact ((measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst))).exp).mul
      (hHm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hKnon (x : ℝ≥0 × ℝ) (f : ℝ≥0 → ℝ) : 0 ≤ K x f :=
    mul_nonneg (Real.exp_nonneg _) (hHB (x.2,f)).1
  have hKb (x : ℝ≥0 × ℝ) (f : ℝ≥0 → ℝ) : K x f ≤ 1 := by
    apply mul_le_one₀
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) x.1.2)
    · exact (hHB (x.2,f)).1
    · exact (hHB (x.2,f)).2
  let f₁ := fun t w => K (S t w) (U t w)
  let f₂ := fun t w => ∫ v, K (S t w) (V v) ∂P
  have hB₁ (t : ℝ≥0) (w : Ω) : ‖f₁ t w‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hKnon _ _)]
    exact hKb _ _
  have hB₂ (t : ℝ≥0) (w : Ω) : ‖f₂ t w‖ ≤ 1 := by
    calc
      ‖f₂ t w‖ ≤ ∫ v, ‖K (S t w) (V v)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ (∫ _ : Ω, (1 : ℝ) ∂P) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const 1)
        exact Eventually.of_forall fun z => by
          change ‖K (S t w) (V z)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hKnon _ _)]
          exact hKb _ _
      _ = 1 := by simp
  have hBridge := integral_recTopCoe_eq_of_cappedIntegralsV1 P τ f₁ f₂ hB₁ hB₂
    (fun n => by
      let E := {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
      let r := fun w => (min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
      obtain ⟨hE,hSm,hUm,hVm,hProd⟩ :=
        lowerStoppedCapFutureProductV1 P F.rightCont A' τ hτ y n
      simp only [hA'] at hSm hUm hVm hProd
      have hv := hVm
      have hc₁ : Measurable (fun w => f₁ (r w) w) := hKm.comp (hSm.prodMk hUm)
      have hc₂ : StronglyMeasurable (fun w => f₂ (r w) w) := by
        apply StronglyMeasurable.integral_prod_right
        exact (hKm.comp ((hSm.comp measurable_fst).prodMk (hv.comp measurable_snd))).stronglyMeasurable
      refine ⟨(hc₁.indicator hE).aestronglyMeasurable,
        (hc₂.measurable.indicator hE).aestronglyMeasurable,?_⟩
      rw [integral_indicator hE, integral_indicator hE]
      exact integral_jointKernel_of_productLawV1 (P.restrict E) P _ _ _ hSm hUm hv hProd
        (Function.uncurry K) hKm (fun z => by
          change |K z.1 z.2| ≤ 1
          rw [abs_of_nonneg (hKnon z.1 z.2)]
          exact hKb z.1 z.2))
  convert hBridge using 1
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    cases hw : τ w with
    | top => simp [hw]
    | coe t =>
      have hr (u : ℝ≥0) : ContinuousWithinAt (U t w) (Ici u) u :=
        ((A.rightCont w (t+u)).comp (continuous_const.add continuous_id).continuousWithinAt
          (fun v hv => add_le_add_right (show u ≤ v from hv) t)).sub continuousWithinAt_const
      simp only [hw]
      dsimp only [WithTop.recTopCoe]
      dsimp only [f₁,K,S]
      rw [hHR _ _ hr]
      have he : lastNegativeVisit (fun s (_ : Unit) => y+A.X (t+s) w) () =
          lastNegativeVisit (fun s (_ : Unit) => y+A.X t w + U t w s) () := by
        unfold lastNegativeVisit
        apply congrArg sSup
        ext z
        simp only [mem_ofPred_eq, U]
        constructor <;> rintro ⟨s,hs,hez,hneg⟩ <;> exact ⟨s,hs,hez,by linarith⟩
      rw [he]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    cases hw : τ w with
    | top => simp [hw]
    | coe t =>
      simp only [hw]
      dsimp only [WithTop.recTopCoe]
      dsimp only [f₂,K,S]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      change Real.exp (-q*(t : ℝ)) * discountedAt q (lastExitShifted A.X (y+A.X t w) v) =
        Real.exp (-q*(t : ℝ)) * H (y+A.X t w, fun s => A.X s v)
      rw [hHR _ _ (A.rightCont v)] <;> rfl
