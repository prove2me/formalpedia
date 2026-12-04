-- Prove2me | solution 1 for stoppedExcursionLifetimeTerminalAndPriorRectangleV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:46:38.810477+00:00
-- url     : https://prove2.me/submissions/f0560c47-d2c1-414e-a912-d3a58d37310e

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_e2.hex_ef.Thm_stoppedExcursionTerminalTestOnSurvivalV8
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s t : NNReal) (hst : s ≤ t)
    (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A)
    (C : Set (Option ExcursionMarkV2)) (hC : MeasurableSet C) :
    let pre (w : Ω) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let alive (u : NNReal) : Set Ω := {w | (u : WithTop NNReal) < life w}
    let Q (u : NNReal) := (P (alive u))⁻¹ • P.restrict (alive u)
    P {w | (t : WithTop NNReal) < life w ∧ pre w ∈ A ∧ term w ∈ C} =
      Q s {w | pre w ∈ A} * ENNReal.ofReal (Real.exp (-q * (t:ℝ))) * P {w | term w ∈ C} := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let pre (w : Ω) := (config w).restrict {a : E | a.1 ≤ s}
  let alive (u : NNReal) : Set Ω := {w | (u : WithTop NNReal) < life w}
  let Q (u : NNReal) := (P (alive u))⁻¹ • P.restrict (alive u)
  let u := t-s
  have ht : s+u = t := add_tsub_cancel_of_le hst
  let B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure E) :=
    {z | (u : WithTop NNReal) < z.1 ∧ z.2.1 ∈ C}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurable_fst.comp measurable_snd) hC)
  have h := hReg s A B hA hB
  have he (x : WithTop NNReal) :
      ((u : WithTop NNReal) < (if x = ⊤ then ⊤ else ((x.untopD 0-s : NNReal) : WithTop NNReal))) ↔
       (t : WithTop NNReal) < x := by
    by_cases hx : x = ⊤
    · simp only [hx,if_true,WithTop.coe_lt_top]
    · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hx
      rw [← hv,if_neg WithTop.coe_ne_top,WithTop.untopD_coe,WithTop.coe_lt_coe,WithTop.coe_lt_coe,
        lt_tsub_iff_right,add_comm u s,ht]
  have hL : P {w | (t : WithTop NNReal) < life w ∧ pre w ∈ A ∧ term w ∈ C} =
      P {w | (s : WithTop NNReal) < life w ∧ pre w ∈ A} *
      P {w | (u : WithTop NNReal) < life w ∧ term w ∈ C} := by
    convert h using 1
    · congr 1
      ext w
      change (_ ∧ _ ∧ _) ↔ ((s : WithTop NNReal) < life w ∧ pre w ∈ A ∧
        ((u : WithTop NNReal) < (if life w = ⊤ then ⊤ else
          (((life w).untopD 0-s : NNReal) : WithTop NNReal)) ∧ term w ∈ C))
      rw [he]
      constructor
      · rintro ⟨hLife,hA',hC'⟩
        exact ⟨(WithTop.coe_le_coe.mpr hst).trans_lt hLife,hA',hLife,hC'⟩
      · rintro ⟨_,ha,ht',hc⟩
        exact ⟨ht',ha,hc⟩
    · rfl
  have hF := stoppedExcursionTerminalTestOnSurvivalV8 P life term config hReg u
    Set.univ MeasurableSet.univ C hC
  have hT : P {w | (u : WithTop NNReal) < life w ∧ term w ∈ C} =
      P (alive u) * P {w | term w ∈ C} := by
    simpa only [Set.mem_univ,true_and,and_true,alive] using hF
  have ha (v : NNReal) : P (alive v) = ENNReal.ofReal (Real.exp (-q * (v:ℝ))) := hSurv v
  have hSurvMul : P (alive t) = P (alive s) * P (alive u) := by
    rw [ha t,ha s,ha u,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← mul_add,← NNReal.coe_add,ht]
  let D : Set Ω := {w | pre w ∈ A}
  have hRate : Q s D * P (alive s) = P {w | (s : WithTop NNReal) < life w ∧ pre w ∈ A} := by
    have hDeq : D ∩ alive s = {w | (s : WithTop NNReal) < life w ∧ pre w ∈ A} := by
      ext w; exact and_comm
    have hRestr : P.restrict (alive s) D = P (D ∩ alive s) := by
      exact Measure.restrict_apply' (measurableSet_lt measurable_const hLife)
    change (((P (alive s))⁻¹ • P.restrict (alive s)) : Measure Ω) D * P (alive s) = _
    rw [Measure.smul_apply,smul_eq_mul,hRestr,hDeq]
    rw [mul_comm (P (alive s))⁻¹, mul_assoc,ENNReal.inv_mul_cancel
      ((ha s).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _),mul_one]
  rw [hL,hT,← hRate,← ha t,hSurvMul]
  ac_rfl
