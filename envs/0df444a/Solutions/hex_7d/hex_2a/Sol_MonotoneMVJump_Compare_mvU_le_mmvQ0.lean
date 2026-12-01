-- Prove2me | solution 1 for MonotoneMVJump.Compare.mvU_le_mmvQ0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:56:30.873158+00:00
-- url     : https://prove2.me/submissions/3a74a4e3-a69f-4c93-aaf0-2a4d0f7587db

import Mathlib
import Definitions.hex_1c.hex_31.Def_MonotoneMVJump_Compare_Problems

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open MonotoneMVJump.Compare

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) [IsProbabilityMeasure M.P]
    (θ : ℝ) (hθ : 0 < θ) (X : Ω → ℝ) (hX : MemLp X 2 M.P) :
    ((M.mvU θ X : ℝ) : EReal) ≤ M.mmvQ0 θ X := by
  refine le_iInf fun Q => le_iInf fun hQ => ?_
  obtain ⟨hQp, hac, hsq⟩ := hQ
  rw [EReal.coe_le_coe_iff]
  set P := M.P
  set ρ : Ω → ℝ := fun ω => (Q.rnDeriv P ω).toReal with hρ
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hfin : ∀ᵐ ω ∂P, Q.rnDeriv P ω < ⊤ := Measure.rnDeriv_lt_top Q P
  have hρ2 : MemLp ρ 2 P := by
    refine ⟨hρm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hsq
    filter_upwards [hfin] with ω hω
    simp [hρ, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_toReal hω.ne]
  have hint1 : ∫ ω, ρ ω ∂P = 1 := by
    rw [hρ, Measure.integral_toReal_rnDeriv hac]; simp
  have hsqI : (∫⁻ ω, Q.rnDeriv P ω ^ 2 ∂P).toReal = ∫ ω, ρ ω ^ 2 ∂P := by
    rw [← integral_toReal ((Measure.measurable_rnDeriv Q P).pow_const 2).aemeasurable
      (by filter_upwards [hfin] with ω hω; exact ENNReal.pow_lt_top hω)]
    simp [hρ, ENNReal.toReal_pow]
  have hQX : ∫ ω, X ω ∂Q = ∫ ω, ρ ω * X ω ∂P := by
    rw [← integral_rnDeriv_smul hac]; rfl
  set m := ∫ ω, X ω ∂P with hm
  have ha : MemLp (fun ω => ρ ω - 1) 2 P := hρ2.sub (memLp_const 1)
  have hb : MemLp (fun ω => X ω - m) 2 P := hX.sub (memLp_const m)
  have hab : Integrable (fun ω => (ρ ω - 1) * (X ω - m)) P := ha.integrable_mul hb
  have ha2 : Integrable (fun ω => (ρ ω - 1) ^ 2) P := ha.integrable_sq
  have hb2 : Integrable (fun ω => (X ω - m) ^ 2) P := hb.integrable_sq
  have hXi : Integrable X P := hX.integrable one_le_two
  have hρi : Integrable ρ P := hρ2.integrable one_le_two
  have hρX : Integrable (fun ω => ρ ω * X ω) P := hρ2.integrable_mul hX
  have hρsq : Integrable (fun ω => ρ ω ^ 2) P := hρ2.integrable_sq
  have hvar : variance X P = ∫ ω, (X ω - m) ^ 2 ∂P :=
    variance_eq_integral hX.aestronglyMeasurable.aemeasurable
  have Ia2 : ∫ ω, (ρ ω - 1) ^ 2 ∂P = ∫ ω, ρ ω ^ 2 ∂P - 1 := by
    have e : (fun ω => (ρ ω - 1) ^ 2) = fun ω => (ρ ω ^ 2 - 2 * ρ ω) + 1 := by
      funext ω; ring
    have i1 : ∫ ω, (ρ ω ^ 2 - 2 * ρ ω) + 1 ∂P = (∫ ω, ρ ω ^ 2 - 2 * ρ ω ∂P) + ∫ ω, (1 : ℝ) ∂P :=
      integral_add (hρsq.sub (hρi.const_mul 2)) (integrable_const _)
    have i2 : ∫ ω, ρ ω ^ 2 - 2 * ρ ω ∂P = (∫ ω, ρ ω ^ 2 ∂P) - ∫ ω, 2 * ρ ω ∂P :=
      integral_sub hρsq (hρi.const_mul 2)
    rw [e, i1, i2, integral_const_mul, hint1]
    simp; ring
  have Iab : ∫ ω, (ρ ω - 1) * (X ω - m) ∂P = ∫ ω, ρ ω * X ω ∂P - m := by
    have e : (fun ω => (ρ ω - 1) * (X ω - m)) =
        fun ω => (ρ ω * X ω - m * ρ ω) - (X ω - m) := by
      funext ω; ring
    have i1 : ∫ ω, (ρ ω * X ω - m * ρ ω) - (X ω - m) ∂P =
        (∫ ω, ρ ω * X ω - m * ρ ω ∂P) - ∫ ω, X ω - m ∂P :=
      integral_sub (hρX.sub (hρi.const_mul m)) (hXi.sub (integrable_const m))
    have i2 : ∫ ω, ρ ω * X ω - m * ρ ω ∂P = (∫ ω, ρ ω * X ω ∂P) - ∫ ω, m * ρ ω ∂P :=
      integral_sub hρX (hρi.const_mul m)
    have i3 : ∫ ω, X ω - m ∂P = (∫ ω, X ω ∂P) - ∫ ω, m ∂P := integral_sub hXi (integrable_const m)
    rw [e, i1, i2, i3, integral_const_mul, hint1, ← hm]
    simp
  have hpt : ∀ ω, 0 ≤ (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) +
      θ / 2 * (X ω - m) ^ 2 := by
    intro ω
    have : (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) + θ / 2 * (X ω - m) ^ 2 =
        (1 / (2 * θ)) * ((ρ ω - 1) + θ * (X ω - m)) ^ 2 := by
      field_simp; ring
    rw [this]; positivity
  have hI : 0 ≤ ∫ ω, (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) +
      θ / 2 * (X ω - m) ^ 2 ∂P := integral_nonneg fun ω => hpt ω
  have j1 : ∫ ω, (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) +
      θ / 2 * (X ω - m) ^ 2 ∂P = (∫ ω, (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) ∂P)
        + ∫ ω, θ / 2 * (X ω - m) ^ 2 ∂P :=
    integral_add ((ha2.const_mul _).add hab) (hb2.const_mul _)
  have j2 : ∫ ω, (1 / (2 * θ)) * (ρ ω - 1) ^ 2 + (ρ ω - 1) * (X ω - m) ∂P =
      (∫ ω, (1 / (2 * θ)) * (ρ ω - 1) ^ 2 ∂P) + ∫ ω, (ρ ω - 1) * (X ω - m) ∂P :=
    integral_add (ha2.const_mul _) hab
  rw [j1, j2, integral_const_mul, integral_const_mul, Ia2, Iab, ← hvar] at hI
  rw [Market.mvU, hQX, hsqI]
  show m - θ / 2 * variance X P ≤ _
  linarith
