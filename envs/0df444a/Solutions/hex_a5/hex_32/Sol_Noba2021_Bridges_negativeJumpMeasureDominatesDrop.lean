-- Prove2me | solution 1 for Noba2021.Bridges.negativeJumpMeasureDominatesDrop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:12:07.834137+00:00
-- url     : https://prove2.me/submissions/5875e10b-9a9d-4709-9ae7-22efaf9565c9

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (X g : ℝ≥0 → ℝ) (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hg : Summable (fun z : Ioc (0:ℝ≥0) T => |g z|))
    (hX : ∀ t ≤ T, X t=b*(t:ℝ)+∑' z : Ioc (0:ℝ≥0) t,g z) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ S : Set ℝ, S.Countable ∧ μ Sᶜ=0) ∧
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → X s-X t ≤ (μ (Ioc (s:ℝ) (t:ℝ))).toReal := by
  classical
  let S := Ioc (0:ℝ≥0) T
  let G (z : S) := max (-g z) 0
  let μ := Measure.sum (fun z : S => ENNReal.ofReal (G z) • Measure.dirac (z.1:ℝ))
  have hG₀ (z : S) : 0 ≤ G z := le_max_right ..
  have hG : Summable G := Summable.of_nonneg_of_le hG₀
    (fun z => max_le (neg_le_abs _) (abs_nonneg _)) hg
  have hμ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hG₀ hG]
    exact ENNReal.ofReal_lt_top⟩
  let A : Set ℝ := (fun z : S => (z.1:ℝ)) '' Function.support G
  have hA : A.Countable := hG.countable_support.image _
  have hMass (a : Set ℝ) (ha : MeasurableSet a) :
      μ a=∑' z : S, ENNReal.ofReal (if (z.1:ℝ)∈a then G z else 0) := by
    unfold μ
    rw [Measure.sum_apply _ ha]
    congr 1
    funext z
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ ha]
    by_cases h : (z.1:ℝ)∈a <;> simp [h]
  have hA0 : μ Aᶜ=0 := by
    rw [hMass _ hA.measurableSet.compl]
    have H (z : S) : ENNReal.ofReal (if (z.1:ℝ)∈Aᶜ then G z else 0)=0 := by
      by_cases h : G z=0
      · simp [h]
      · have hz : (z.1:ℝ)∈A := ⟨z,h,rfl⟩
        simp [hz]
    calc
      _ = ∑' z : S, (0:ℝ≥0∞) := tsum_congr (fun z => by
        by_cases h : (z.1:ℝ)∈Aᶜ <;> simpa [h] using H z)
      _ = 0 := tsum_zero
  refine ⟨μ,hμ,⟨A,hA,hA0⟩,?_⟩
  intro s t hst htT
  let u (t : ℝ≥0) (z : S) := if z.1 ≤ t then g z else 0
  have hu (t : ℝ≥0) : Summable (u t) :=
    Summable.of_norm_bounded hg (fun z => by unfold u; split_ifs <;> simp [Real.norm_eq_abs])
  have he (v : ℝ≥0) (hv : v ≤ T) : X v=b*(v:ℝ)+∑' z : S,u v z := by
    let B : Set S := {z | z.1 ≤ v}
    let e : Ioc (0:ℝ≥0) v ≃ B :=
      { toFun := fun z => ⟨⟨z.1,⟨z.2.1,z.2.2.trans hv⟩⟩,z.2.2⟩
        invFun := fun z => ⟨z.1.1,⟨z.1.2.1,z.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hh := e.tsum_eq (fun z : B => g z.1.1)
    have hB := tsum_subtype B (fun z : S => g z.1)
    change (∑' z : B,g z.1.1)=∑' z : S,u v z at hB
    rw [hX v hv]
    congr 1
    exact hh.trans hB
  let F (z : S) := if (z.1:ℝ)∈Ioc (s:ℝ) (t:ℝ) then G z else 0
  have hF₀ (z : S) : 0 ≤ F z := by unfold F; split_ifs <;> simp [hG₀]
  have hF : Summable F := Summable.of_nonneg_of_le hF₀
    (fun z => by unfold F; split_ifs <;> simp [hG₀]) hG
  have hC (z : S) : u s z-u t z ≤ F z := by
    by_cases hzs : z.1 ≤ s
    · have hzt := hzs.trans hst
      simpa only [u,hzs,hzt,if_true,sub_self] using hF₀ z
    · by_cases hzt : z.1 ≤ t
      · have hmem : (z.1:ℝ)∈Ioc (s:ℝ) (t:ℝ) :=
          ⟨by exact_mod_cast lt_of_not_ge hzs,by exact_mod_cast hzt⟩
        simp only [u,hzs,hzt,if_false,if_true,zero_sub,F,if_pos hmem]
        exact le_max_left ..
      · simpa only [u,hzs,hzt,if_false,sub_self] using hF₀ z
  have hS := (Summable.tsum_le_tsum hC ((hu s).sub (hu t)) hF)
  rw [(hu s).tsum_sub (hu t)] at hS
  have hd : b*(s:ℝ) ≤ b*(t:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hb
  have hF' : (μ (Ioc (s:ℝ) (t:ℝ))).toReal=∑' z,F z := by
    have hG' : μ (Ioc (s:ℝ) (t:ℝ))=∑' z,ENNReal.ofReal (F z) := by
      rw [hMass _ measurableSet_Ioc]
      apply tsum_congr
      intro z
      unfold F
      split_ifs <;> rfl
    rw [hG',← ENNReal.ofReal_tsum_of_nonneg hF₀ hF,ENNReal.toReal_ofReal (tsum_nonneg hF₀)]
  rw [hF',he s (hst.trans htT),he t htT]
  linarith
