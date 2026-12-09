-- Prove2me | solution 1 for Noba2021.Bridges.pureJumpCumulativeHasDerivativeZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:50.102066+00:00
-- url     : https://prove2.me/submissions/cfbd8351-7350-4d3b-ae30-8a41de5773b1

import Theorems.hex_bd.hex_76.Thm_Noba2021_Bridges_finiteMeasureCumulativeStieltjes
import Theorems.hex_f0.hex_b4.Thm_Noba2021_Bridges_stieltjesSingularHasDerivativeZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {ι : Type} (x : ι → ℝ) (g : ι → ℝ) (hg : Summable (fun i => |g i|)) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt
      (fun t => ∑' i, if x i ≤ t then g i else 0) 0 t := by
  classical
  have oneSide (f : ι → ℝ) (hf : Summable f) (hn : ∀ i, 0≤f i) :
      ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt
        (fun t => ∑' i, if x i ≤ t then f i else 0) 0 t := by
    let μ := Measure.sum (fun i => ENNReal.ofReal (f i) • Measure.dirac (x i))
    have hMass (t : ℝ) : μ (Iic t)=∑' i, ENNReal.ofReal (if x i≤t then f i else 0) := by
      unfold μ
      rw [Measure.sum_apply _ measurableSet_Iic]
      congr 1
      funext i
      rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iic]
      by_cases h : x i≤t <;> simp [h,Pi.single_apply,Set.mem_Iic]
    have hμ : IsFiniteMeasure μ := ⟨by
      unfold μ
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg hn hf]
      exact ENNReal.ofReal_lt_top⟩
    have hSing : μ ⟂ₘ (volume : Measure ℝ) := by
      let S : Set ℝ := x '' Function.support f
      have hS : S.Countable := hf.countable_support.image x
      refine ⟨Sᶜ,hS.measurableSet.compl,?_,by simpa only [compl_compl] using hS.measure_zero (volume : Measure ℝ)⟩
      unfold μ
      rw [Measure.sum_apply _ hS.measurableSet.compl]
      have hA (i : ι) : (ENNReal.ofReal (f i) • Measure.dirac (x i)) Sᶜ=0 := by
        rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hS.measurableSet.compl]
        by_cases h0 : f i=0
        · simp [h0]
        · have hmem : x i∈S := ⟨i,h0,rfl⟩
          simp [hmem]
      simp_rw [hA,tsum_zero]
    obtain ⟨A,hA,hM⟩ := Noba2021.Bridges.finiteMeasureCumulativeStieltjes μ
    have hAE := Noba2021.Bridges.stieltjesSingularHasDerivativeZero A (hM.symm ▸ hSing)
    have hE (t : ℝ) : A t=∑' i, if x i≤t then f i else 0 := by
      have hN (i : ι) : 0≤(if x i≤t then f i else 0) := by split_ifs <;> simp [hn]
      have hS : Summable (fun i => if x i≤t then f i else 0) :=
        Summable.of_nonneg_of_le hN (fun i => by split_ifs <;> simp [hn]) hf
      rw [hA,hMass,← ENNReal.ofReal_tsum_of_nonneg hN hS,ENNReal.toReal_ofReal (tsum_nonneg hN)]
    simpa only [funext hE] using hAE
  let fp (i : ι) := max (g i) 0
  let fn (i : ι) := max (-g i) 0
  have hp0 (i : ι) : 0≤fp i := le_max_right .. 
  have hn0 (i : ι) : 0≤fn i := le_max_right ..
  have hp (i : ι) : fp i≤|g i| := max_le (le_abs_self _) (abs_nonneg _)
  have hn (i : ι) : fn i≤|g i| := max_le (neg_le_abs _) (abs_nonneg _)
  have hs₁ := Summable.of_nonneg_of_le hp0 hp hg
  have hs₂ := Summable.of_nonneg_of_le hn0 hn hg
  have hEq : (fun t => ∑' i, if x i ≤ t then g i else 0) =
      fun t => (∑' i, if x i≤t then fp i else 0)-(∑' i, if x i≤t then fn i else 0) := by
    funext t
    have hP : Summable (fun i => if x i≤t then fp i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [hp0]) (fun i => by split_ifs <;> simp [hp0]) hs₁
    have hN : Summable (fun i => if x i≤t then fn i else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [hn0]) (fun i => by split_ifs <;> simp [hn0]) hs₂
    rw [← hP.tsum_sub hN]
    congr 1
    funext i
    by_cases h : x i≤t <;> simp [h,fp,fn]
  rw [hEq]
  filter_upwards [oneSide fp hs₁ hp0,oneSide fn hs₂ hn0] with t ht ht'
  simpa only [sub_zero,Pi.sub_def] using ht.sub ht'
