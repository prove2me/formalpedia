-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_negative_point_two_discount_means_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:04.135465+00:00
-- url     : https://prove2.me/submissions/4deeb553-8df9-4bb9-898d-2755f1ddd1fa

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_b4.hex_d7.Thm_Kyprianou_Ch08_StageB_actual_negative_point_clocks
import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Theorems.hex_54.hex_c9.Thm_Kyprianou_Ch08_StageB_negative_point_two_discount_restart_product
import Theorems.hex_57.hex_cd.Thm_Kyprianou_Ch08_StageB_two_discount_payoffs_real_from_lintegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- On the complete sample space, the actual fixed negative point and
    overshoot means agree, and both actual payoffs are measurable. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X L : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hNoPos : ∀ w t, 0 < t → X t w ≤ L t w)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (p u x c : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hx : 0 < x) (hc : 0 ≤ c)
    (hBefore : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = -x → tauMinus X (-x) w ≤ (t : WithTop ℝ≥0))
    (hPass : ∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) :
    Measurable (hitTwoTimePayoff X p u x) ∧ Measurable (downEsscherPayoff X p c x) ∧
    (∫ w, hitTwoTimePayoff X p u x w ∂P) = ∫ w, downEsscherPayoff X p c x w ∂P := by
  classical
  let τ := tauMinus X (-x)
  let T := hitNegative X x
  let E : Set Ω := {w | τ w ≠ ⊤}
  let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let Z : Ω → ℝ := fun w => -x-X (r w) w
  let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
  let R : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  let A : Ω → ℝ≥0 × ℝ := fun w => (r w,-X (r w) w)
  let μ := P.restrict E
  let ρ := P.map R
  obtain ⟨hT,hDefNonneg,hClock⟩ := actual_negative_point_clocks P X L hX hJ hR hL hNoPos hUp x hx hBefore
  change ∀ᵐ w ∂P, τ w ≠ ⊤ → T w = (r w : WithTop ℝ≥0) +
    tauPlus (fun t (_ : Unit) => Y w t) (Z w) () at hClock
  obtain ⟨hτ,hOld⟩ := strictLowerStoppedTimeDeficitProductComplete P X hX hJ hR (-x)
  change Measure.map (fun w => (A w,Y w)) μ = (μ.map A).prod ρ at hOld
  have hEm : MeasurableSet E := (hτ (measurableSet_singleton ⊤)).compl
  have hr : Measurable r := hτ.untopD 0
  have hVal : Measurable (fun w => X (r w) w) := hJ.comp (hr.prodMk measurable_id)
  have hA : Measurable A := hr.prodMk hVal.neg
  have hY : Measurable Y := measurable_pi_lambda _ fun t =>
    (hJ.comp ((hr.add_const t).prodMk measurable_id)).sub hVal
  let K : ℝ≥0 × ℝ → ℝ≥0 × ℝ := fun y => (y.1,y.2-x)
  have hK : Measurable K := measurable_fst.prodMk (measurable_snd.sub_const x)
  have hLaw : Measure.map (fun w => ((r w,Z w),Y w)) μ =
      (μ.map (fun w => (r w,Z w))).prod ρ := by
    haveI : IsFiniteMeasure (μ.map A) := Measure.isFiniteMeasure_map μ A
    haveI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map P R
    have h := congrArg (Measure.map (Prod.map K (id : (ℝ≥0 → ℝ) → _))) hOld
    rw [Measure.map_map (hK.prodMap measurable_id) (hA.prodMk hY),
      ← Measure.map_prod_map _ _ hK measurable_id, Measure.map_id, Measure.map_map hK hA] at h
    have hAZ (w : Ω) : K (A w) = (r w,Z w) := by
      dsimp [K,A,Z]
      congr 1
      ring
    simpa only [Function.comp_def, Prod.map_apply, id_eq, hAZ] using h
  have hDef (w : Ω) (hw : τ w ≠ ⊤) : X (r w) w ≤ -x := by
    apply sub_nonneg.mp
    exact hDefNonneg w hw
  have hNeg : ∀ᵐ w ∂μ, 0 ≤ Z w := by
    have hm : ∀ᵐ w ∂μ, w ∈ E := self_mem_ae_restrict hEm
    exact hm.mono fun w hw => sub_nonneg.mpr (hDef w hw)
  have hOne := negative_point_two_discount_restart_product P X hJ hR p u x c hτ hNeg hLaw hClock hPass
  have hRint : (∫⁻ w, ENNReal.ofReal (downEsscherPayoff X p c x w) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p*(r w : ℝ)+c*(X (r w) w+x))) ∂P := by
    rw [← lintegral_indicator hEm]
    apply lintegral_congr
    intro w
    change ENNReal.ofReal (match τ w with
      | ⊤ => 0
      | (s : ℝ≥0) => Real.exp (-p*(s : ℝ)+c*(X s w+x))) = _
    cases hv : τ w with
    | top =>
      have hn : w ∉ E := by simp [E,hv]
      rw [Set.indicator_of_notMem hn]
      simp
    | coe s =>
      have hm : w ∈ E := by
        change τ w ≠ ⊤
        rw [hv]
        exact WithTop.coe_ne_top
      rw [Set.indicator_of_mem hm]
      have hrw : r w = s := by
        change (τ w).untopD 0 = s
        rw [hv, WithTop.untopD_coe]
      rw [hrw]
  have hOrder : ∀ᵐ w ∂P, τ w ≠ ⊤ → τ w ≤ T w := by
    filter_upwards [hClock] with w hw
    intro hf
    have ht : τ w = (r w : WithTop ℝ≥0) := by
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hf
      change τ w = (((τ w).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)
      rw [← hs, WithTop.untopD_coe]
    rw [ht, hw hf]
    exact le_add_of_nonneg_right bot_le
  exact two_discount_payoffs_real_from_lintegral P X hJ p u x c hp hu hc
    hτ hT hOrder hDef (hOne.trans hRint.symm)
