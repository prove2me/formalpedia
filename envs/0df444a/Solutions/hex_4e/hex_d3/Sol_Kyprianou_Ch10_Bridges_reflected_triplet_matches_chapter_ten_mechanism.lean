-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflected_triplet_matches_chapter_ten_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:12:13.722333+00:00
-- url     : https://prove2.me/submissions/940e39ce-b195-4bcc-9df4-14294f68cbe1

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0) :
    let ν := T.jumps.map (fun z : Time => -(z : ℝ))
    ν (Ici 0) = 0 ∧
    (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ ∧
    ∀ θ : Time, AvramDividend.Classical.laplaceExponent
      (-T.drift) (Real.sqrt (T.gaussianVariance : ℝ)) ν (θ : ℝ) = Mechanism.psi T θ := by
  let f := fun z : Time => -(z : ℝ)
  have hf : Measurable f := NNReal.continuous_coe.measurable.neg
  dsimp only
  have hPre : f ⁻¹' Ici (0 : ℝ) = {0} := by
    ext z
    simp only [mem_preimage,mem_Ici, mem_singleton_iff,f,neg_nonneg]
    exact ⟨fun h => NNReal.coe_eq_zero.mp (le_antisymm h z.coe_nonneg),by rintro rfl; simp⟩
  have hz : (T.jumps.map f) (Ici 0) = 0 := by
    rw [Measure.map_apply hf measurableSet_Ici,hPre,T.no_zero_atom]
  refine ⟨hz,?_ ,?_⟩
  · rw [lintegral_map (by fun_prop) hf]
    convert T.second_order_integrable using 2
    funext z
    dsimp [f]
    rw [neg_sq, ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_pow z.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  · intro θ
    let G := fun y : ℝ => Real.exp ((θ : ℝ) * y) - 1 -
      (θ : ℝ) * y * (Ioo (-1 : ℝ) 1).indicator 1 y
    have hI : Measurable ((Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioo
    have hG : Measurable G := by
      have hm : Measurable (fun y : ℝ => (θ : ℝ) * y) := measurable_const.mul measurable_id
      exact ((Real.continuous_exp.measurable.comp hm).sub measurable_const).sub (hm.mul hI)
    have hfull : (T.jumps.map f).restrict (Iio (0 : ℝ)) = T.jumps.map f := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      rw [show {a : ℝ | ¬ a ∈ Iio (0 : ℝ)} = Ici 0 by ext; simp]
      exact hz
    have hJ (z : Time) : G (f z) = Mechanism.jumpIntegrand θ z := by
      have hc (hz0 : z < 1) : -(z : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
        have hz' : (z : ℝ) < 1 := by exact_mod_cast hz0
        exact ⟨by linarith,by linarith [z.coe_nonneg]⟩
      have hc' (hz0 : ¬ z < 1) : -(z : ℝ) ∉ Ioo (-1 : ℝ) 1 := by
        intro h
        apply hz0
        exact_mod_cast (show (z : ℝ) < 1 by linarith [h.1])
      dsimp [G,f,Mechanism.jumpIntegrand]
      by_cases h : z < 1
      · rw [indicator_of_mem (hc h),if_pos h, show (θ : ℝ) * -(z : ℝ) = -(θ : ℝ) * (z : ℝ) by ring]
        simp
      · rw [indicator_of_notMem (hc' h),if_neg h, show (θ : ℝ) * -(z : ℝ) = -(θ : ℝ) * (z : ℝ) by ring]
        simp
    change (-T.drift) * (θ : ℝ) + Real.sqrt (T.gaussianVariance : ℝ)^2 * (θ : ℝ)^2 / 2 +
      (∫ y in Iio (0 : ℝ), G y ∂T.jumps.map f) = Mechanism.psi T θ
    rw [hfull,integral_map hf.aemeasurable hG.aestronglyMeasurable]
    simp only [hJ,Real.sq_sqrt T.gaussianVariance.coe_nonneg,Mechanism.psi,
      hk,NNReal.coe_zero,neg_zero,zero_sub]
    ring
