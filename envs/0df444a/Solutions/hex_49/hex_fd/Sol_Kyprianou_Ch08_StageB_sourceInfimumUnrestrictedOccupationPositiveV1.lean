-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumUnrestrictedOccupationPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:16.988159+00:00
-- url     : https://prove2.me/submissions/98e3a449-10d0-4e86-81a6-f1c9329bef0c

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_17.hex_0f.Thm_Kyprianou_Ch08_StageB_sourceInfimumOriginResolventPositiveV1
import Theorems.hex_ec.hex_c3.Thm_Kyprianou_Ch08_StageB_sourceInfimumOccupationRawLowerSplitV1
import Theorems.hex_48.hex_3a.Thm_Kyprianou_Ch08_StageB_sourceSuppliedDownwardTransformPositiveV1
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_b3.hex_6c.Thm_Kyprianou_Ch08_StageB_p2m87_qpos_halfline_density_nonneg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem unrestrictedScaleMeas {ψ W : ℝ → ℝ} {q : ℝ} (hW : IsQScale ψ q W) :
    Measurable W := by
  classical
  have hEq : (Ici 0).piecewise W (fun _ => 0) = W := by
    funext z
    by_cases hz : 0 ≤ z
    · simp [Set.piecewise, hz]
    · simp [Set.piecewise, hz, hW.2.1 z (lt_of_not_ge hz)]
  rw [← hEq]
  exact hW.2.2.2.1.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x : ℝ) (hq : 0 < q) (hx : 0 ≤ x) :
    let F : ℝ → ℝ := fun y =>
      Zscale q (W q) x * (Phi ψ q / q * Real.exp (-(Phi ψ q) * y)) - W q (x-y)
    Measurable F ∧ (∀ y : ℝ, 0 ≤ y → 0 ≤ F y) ∧
      IsResolvent P (reflectAtInf D.X x) q
        ((volume.restrict (Set.Ici 0)).withDensity (fun y => ENNReal.ofReal (F y)))
 := by
  let φ := Phi ψ q
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let E (y : ℝ) := φ/q * Real.exp (-φ*y)
  let F (y : ℝ) := Zscale q (W q) x * E y - W q (x-y)
  let K (y : ℝ) := killedHalflineDensity ψ q (W q) x y
  let V0 := μ.withDensity (fun y => ENNReal.ofReal (E y))
  let d := downExpectation P D.X q x
  have hD := sourceSuppliedDownwardTransformPositiveV1 Ω P D ψ W hψ hW q x hq
  have hd0 : 0 ≤ d := by
    apply integral_nonneg
    intro ω
    change 0 ≤ discountedAt q (tauMinus (shifted D.X x) 0 ω)
    cases he : tauMinus (shifted D.X x) 0 ω with
    | top => simp [he,discountedAt]
    | coe t => simpa only [he,discountedAt] using
        (Real.exp_pos (-q * (t : ℝ))).le
  have hKm : Measurable K := by
    have hM := unrestrictedScaleMeas (hW q hq.le)
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul_const _).sub
      (hM.comp (measurable_const.sub measurable_id))
  have hK0 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ K y :=
    p2m87_qpos_halfline_density_nonneg Ω P D ψ W hψ hW q x y hq hx hy
  have hEm : Measurable E :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hE0 (y : ℝ) : 0 ≤ E y :=
    mul_nonneg (div_nonneg hD.1.le hq.le) (Real.exp_nonneg _)
  have hId (y : ℝ) : K y + d * E y = F y := by
    have he := hD.2
    change d = Zscale q (W q) x - q/φ * W q x at he
    change Real.exp (-φ*y) * W q x - W q (x-y) + d * E y = F y
    rw [he]
    have hφ : φ ≠ 0 := hD.1.ne'
    have hE : q / φ * E y = Real.exp (-φ*y) := by
      dsimp only [E]
      field_simp [hq.ne',hφ]
    calc
      _ = Zscale q (W q) x * E y - W q (x-y) +
          W q x * (Real.exp (-φ*y) - q/φ * E y) := by ring
      _ = F y := by rw [hE,sub_self,mul_zero,add_zero]
  change Measurable F ∧ (∀ y : ℝ, 0 ≤ y → 0 ≤ F y) ∧ _
  refine ⟨(measurable_const.mul hEm).sub
    ((unrestrictedScaleMeas (hW q hq.le)).comp (measurable_const.sub measurable_id)),
    fun y hy => hId y ▸ add_nonneg (hK0 y hy) (mul_nonneg hd0 (hE0 y)),?_⟩
  have hV0 : IsResolvent P (reflectAtInf D.X 0) q V0 :=
    sourceInfimumOriginResolventPositiveV1 Ω P D ψ W hψ hW q hq
  obtain ⟨Vk,hVk,hK⟩ := source_result8_8_v2 Ω P D ψ W hψ hW q x hq.le hx
  have hOcc := sourceInfimumOccupationRawLowerSplitV1 Ω P D q x hq hx V0 Vk hV0 hVk
  have hAdd : Vk + ENNReal.ofReal d • V0 = μ.withDensity (fun y => ENNReal.ofReal (F y)) := by
    rw [hK]
    change μ.withDensity (fun y => ENNReal.ofReal (K y)) + ENNReal.ofReal d • V0 = _
    unfold V0
    rw [← withDensity_smul (ENNReal.ofReal d) hEm.ennreal_ofReal,
      ← withDensity_add_left hKm.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    change ENNReal.ofReal (K y) + ENNReal.ofReal d * ENNReal.ofReal (E y) = ENNReal.ofReal (F y)
    rw [← ENNReal.ofReal_mul hd0, ← ENNReal.ofReal_add (hK0 y hy) (mul_nonneg hd0 (hE0 y)),hId]
  rw [← hAdd]
  exact hOcc
