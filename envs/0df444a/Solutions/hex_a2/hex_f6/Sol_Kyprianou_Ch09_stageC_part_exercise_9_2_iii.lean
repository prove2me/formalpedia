-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_part_exercise_9_2_iii
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T06:00:34.588358+00:00
-- url     : https://prove2.me/submissions/1a5e9e03-9037-4415-8d07-9e377ffd2bc5

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_a5.hex_21.Thm_Kyprianou_Ch09_B1_sourceRussianGameScaleInputsV1
import Theorems.hex_b0.hex_43.Thm_Kyprianou_Ch09_B1_sourceRussianFreshAnyBarrierV1
import Theorems.hex_39.hex_08.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowSourceSaddleV1
import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch09_B1_sourceRussianGameOriginSlopeV1
import Theorems.hex_fe.hex_eb.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateKinkV1
import Theorems.hex_a1.hex_2a.Thm_Kyprianou_Ch09_B1_sourceRussianBorelKernelV1
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_5d.hex_88.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromBVV1
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
import Theorems.hex_09.hex_a0.Thm_Kyprianou_Ch09_sourceBVNegativeTailsFromStrictExponentLossV1
import Theorems.hex_a8.hex_fb.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownAdmissibleV1
import Theorems.hex_aa.hex_b0.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownFiniteOfBlockV1
import Theorems.hex_7a.hex_42.Thm_Kyprianou_Ch09_B1_sourceBVBoundedEsscherOptionalV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch09 Kyprianou.Ch09.B1

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q δ : ℝ) (W : ℝ → ℝ)
    (hX : B1.SourceModel P X F)
    (hBV : B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hqd : q < d)
    (hδ : 0 < δ) (hScale : B1.IsScale ψ q W),
    ∀ z : ℝ, 0 < z → z < B1.russianThreshold q W →
      B1.scaleZ q W z = 1 + δ →
      ∀ x : ℝ, 0 ≤ x →
        B1.russianGameValue P F X q x δ =
          Real.exp x * B1.scaleZ q W (z - x) ∧
        B1.RussianGameSaddle P F X q x δ
          (fun ω => B1.firstStrictReflectedAbove X x z ω)
          (fun ω => sInf {t : WithTop ℝ≥0 |
            ∃ s : ℝ≥0,
              0 < s ∧ max x
                (B1.pathSupAt X s ω) - X s ω = 0 ∧
                t = (s : WithTop ℝ≥0)}) ∧
        ContinuousAt
          (fun y : ℝ => Real.exp y * B1.scaleZ q W (z - y)) z ∧
        ¬ B1.SmoothFitAt
          (fun y : ℝ => Real.exp y * B1.scaleZ q W (z - y)) z := by
  intro Ω m P pp F X ψ d S J q δ W hX hBV hψ hq hqd hδ hW z hz hza hPenalty x hx
  have hq0 := hψ.trans hq
  obtain ⟨D,hDX,hDψ,V,hV,hDom,hφ,hMon,hTilt,hW0,ha,ha0⟩ :=
    sourceRussianGameScaleInputsV1 P F X ψ d S J q W hX hBV hq hq0 hqd hW
  have hGap : q * W z ≤ scaleZ q W z := by
    obtain ⟨_, he, hp⟩ := sourceRussianGameOriginSlopeV1 q z W hz hza hW.2.2.1
    linarith
  let c := (scaleZ q W z - q*W z) / (Phi ψ q - 1)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hGap) (sub_nonneg.mpr hφ.le)
  obtain ⟨H,hHm,hH⟩ := sourceRussianBorelKernelV1 z
  obtain ⟨hXm,hG⟩ := sourceBVGoodPathsV1 P F X ψ d S J hX hBV
  have hVq := (sourceScaleEqChapterEightV1 ψ q W (V q) hW (hV q hq0.le) hDom).symm
  have hFresh := sourceRussianFreshAnyBarrierV1 P D ψ q z W V hDψ hV hVq hq0 hφ hW hGap
    (by simpa only [hDX] using hXm) (by simpa only [hDX] using hG) H hHm hH
  rw [hDX] at hFresh
  obtain ⟨Δ,hΔ,hNeg⟩ := sourceBVNegativeTailsFromStrictExponentLossV1 P F X S ψ d J
    hX hBV (hq.trans hqd) (-z) (neg_neg_of_pos hz)
  have hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z) :=
    ⟨sourceRussianStrictDrawdownAdmissibleV1 P F X ψ d S J x z hX hBV hz,
      sourceRussianStrictDrawdownFiniteOfBlockV1 P F X ψ d S J x z Δ hX hBV hΔ hNeg.ne'⟩
  let σs := fun w => sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0,
    0 < s ∧ max x (pathSupAt X s w) - X s w = 0 ∧ t = (s : WithTop ℝ≥0)}
  obtain ⟨hσ,hGeom⟩ := sourceWriterContactFromBVV1 P F X ψ d S J hX hBV x q hx hq0
  have hFrozen : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σs w →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x := hGeom.mono (fun _ hw => hw.2.2.1)
  have hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs w = ↑t →
      max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0 :=
    hGeom.mono (fun _ hw t ht => sub_eq_zero.mpr (hw.2.2.2 t ht).symm)
  have hOpt (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ht : AdmissibleStop F τ)
      (hb : ∀ w, τ w ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)) :
      let T := fun w => (τ w).untopD (0 : ℝ≥0)
      let B := fun w => Real.exp (Phi ψ q * X (T w) w - q * (T w : ℝ))
      Integrable B P ∧ (∫ w, B w ∂P) = 1 := by
    intro T B
    have he (w : Ω) : (T w : WithTop ℝ≥0) = τ w := by
      change (↑((τ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0) = τ w
      have hn : τ w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb w)
      lift τ w to ℝ≥0 using hn with t
      rfl
    have hTst : IsStoppingTime F (fun w => (T w : WithTop ℝ≥0)) := by
      rw [show (fun w => (T w : WithTop ℝ≥0)) = τ from funext he]
      exact ht
    have hTb (w : Ω) : T w ≤ (n : ℝ≥0) := WithTop.coe_le_coe.mp ((he w).trans_le (hb w))
    exact sourceBVBoundedEsscherOptionalV1 P F X ψ d S J hX hBV (Phi ψ q) q
      (zero_lt_one.trans hφ).le hq0.le hDom.1.2.1.2 T hTst (n : ℝ≥0) hTb
  obtain ⟨hValue,hSaddle⟩ := sourceRussianGameLowSourceSaddleV1 P F X ψ d S J
    q x z (Phi ψ q) c δ W hX hBV hψ hq hx hz.le hφ hc hδ.le
    hW hTilt hPenalty H hHm hH hτ σs hσ hFrozen hContact hFresh hOpt
  obtain ⟨hFit,_,_,_,hNS⟩ :=
    sourceRussianCandidateKinkV1 q d z W hq0 hBV.1 hW.1 hW.2.2.1 hW0
  exact ⟨hValue,hSaddle,hFit,hNS⟩
