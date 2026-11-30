-- Prove2me | solution 1 for NullConeJT.global_ads_chart_and_incoming_null_rays
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:58:26.080137+00:00
-- url     : https://prove2.me/submissions/761ca95b-235f-40ef-8adf-6e3e561cf14f

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open NullConeJT Set

theorem solution (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS) (cornerDomain : σS < Real.pi / 2) :
    let timeCoframe : OneForm := fun p => (L / Real.cos p.2, 0)
    let spaceCoframe : OneForm := fun p => (0, L / Real.cos p.2)
    let spin : OneForm := fun p => (Real.tan p.2, 0)
    let right : ℝ → Point := fun s => (s - σS, s)
    let left : ℝ → Point := fun s => (s - σS, -s)
    (∀ p : Point, |p.2| < Real.pi / 2 →
        (∀ i, constraints timeCoframe spaceCoframe spin L p i = 0) ∧
        (∀ v : ℝ × ℝ, metric timeCoframe spaceCoframe p v v =
          L^2 / Real.cos p.2 ^ 2 * (-(v.1^2) + v.2^2)) ∧
        scalarCurvature timeCoframe spaceCoframe spin p = -2 / L^2) ∧
    (∀ s ∈ Icc 0 σS,
      |(right s).2| < Real.pi / 2 ∧ |(left s).2| < Real.pi / 2 ∧
      (right s).1 = |(right s).2| - σS ∧ (left s).1 = |(left s).2| - σS ∧
      metric timeCoframe spaceCoframe (right s) (1, 1) (1, 1) = 0 ∧
      metric timeCoframe spaceCoframe (left s) (1, -1) (1, -1) = 0) ∧
    right 0 = (-σS, 0) ∧ left 0 = (-σS, 0) ∧ right σS = (0, σS) ∧ left σS = (0, -σS) ∧ left σS ≠ right σS := by
  let e0 : OneForm := fun p => (L / Real.cos p.2, 0)
  let e1 : OneForm := fun p => (0, L / Real.cos p.2)
  let spin : OneForm := fun p => (Real.tan p.2, 0)
  let right : ℝ → Point := fun s => (s - σS, s)
  let left : ℝ → Point := fun s => (s - σS, -s)
  have metricEq (p : Point) (v : ℝ × ℝ) : metric e0 e1 p v v =
      L^2 / Real.cos p.2 ^ 2 * (-(v.1^2) + v.2^2) := by
    simp only [metric, e0, e1, zero_mul, add_zero, zero_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hcos : Real.cos p.2 ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hp)).ne'
    have dsec : HasDerivAt (fun s => L / Real.cos s)
        (L * Real.sin p.2 / Real.cos p.2 ^ 2) p.2 := by
      have h := (hasDerivAt_const p.2 L).div (Real.hasDerivAt_cos p.2) hcos
      have form : (fun s : ℝ => L / Real.cos s) = (fun _ : ℝ => L) / Real.cos := by
        ext s
        rfl
      rw [form]
      simpa using h
    have d0 : exterior e0 p = -(L * Real.sin p.2 / Real.cos p.2 ^ 2) := by
      simp [exterior, e0, dsec.deriv]
    have d1 : exterior e1 p = 0 := by simp [exterior, e1]
    have dw : exterior spin p = -(1 / Real.cos p.2 ^ 2) := by
      simp [exterior, spin, (Real.hasDerivAt_tan hcos).deriv]
    refine ⟨?_, metricEq p, ?_⟩
    · intro i
      fin_cases i
      · change exterior e0 p + wedge (spin p) (e1 p) = 0
        rw [d0]
        simp [wedge, spin, e1, Real.tan_eq_sin_div_cos]
        field_simp [hcos]; ring
      · change exterior e1 p + wedge (spin p) (e0 p) = 0
        rw [d1]
        simp [wedge, spin, e0]
      · change exterior spin p + (L ^ 2)⁻¹ * wedge (e0 p) (e1 p) = 0
        rw [dw]
        simp only [wedge, e0, e1, mul_zero, sub_zero]
        field_simp [hcos, radius.ne']
        ring
    · change 2 * exterior spin p / wedge (e0 p) (e1 p) = -2 / L^2
      rw [dw]
      simp only [wedge, e0, e1, mul_zero, sub_zero]
      field_simp [hcos, radius.ne']
  · intro s hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change |s| < Real.pi / 2
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt cornerDomain
    · change |(-s)| < Real.pi / 2
      rw [abs_neg, abs_of_nonneg hs.1]
      exact hs.2.trans_lt cornerDomain
    · change s - σS = |s| - σS
      rw [abs_of_nonneg hs.1]
    · change s - σS = |(-s)| - σS
      rw [abs_neg, abs_of_nonneg hs.1]
    · change metric e0 e1 (right s) (1, 1) (1, 1) = 0
      rw [metricEq]
      norm_num
    · change metric e0 e1 (left s) (1, -1) (1, -1) = 0
      rw [metricEq]
      norm_num
  · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro same
    have eq : -σS = σS := congrArg Prod.snd same
    linarith
