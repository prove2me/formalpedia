-- Prove2me | solution 1 for Helfgott.prop_9_5_1_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T14:04:40.905528+00:00
-- url     : https://prove2.me/submissions/2e9f2142-0e0c-4e06-9e4b-deaccd9790e5

import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
import Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7
import Definitions.hex_20.hex_f1.Def_Helfgott_MellinG8
import Definitions.hex_e6.hex_ed.Def_Helfgott_MellinG9
import Definitions.hex_2b.hex_41.Def_Helfgott_MellinG10
import Definitions.hex_07.hex_de.Def_Helfgott_MellinG11
import Definitions.hex_b1.hex_5b.Def_Helfgott_MellinG12
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Mathlib

open Real MeasureTheory
open scoped BigOperators Classical DirichletCharacter

theorem solution {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) :
    |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n *
        Helfgott.etaPlus ((n : ℝ) / x) ^ 2) -
      x * ∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)| ≤
      1e-8 * (x * Real.log x) := by
  have hK : ∀ t : ℝ, Helfgott.bandLimitedMajorKernel 200 t =
      TernaryGoldbach.Helfgott.hH 200 t := by
    intro t
    unfold Helfgott.bandLimitedMajorKernel Helfgott.mellinConv
      TernaryGoldbach.Helfgott.hH
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (show ∀ᵐ w : ℝ ∂(volume.restrict (Set.Ioi 0)), w ≠ 1 by
        rw [ae_iff]
        simp)] with w hwpos hwne
    have e1 : Helfgott.majorKernel (t / w) = TernaryGoldbach.Helfgott.hBase (t / w) := by
      unfold Helfgott.majorKernel TernaryGoldbach.Helfgott.hBase
      by_cases h : t / w ∈ Set.Icc (0 : ℝ) 2 <;> simp [h]
    have hlog : Real.log w ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hwpos hwne
    have e2 : Helfgott.bandKernel 200 w = TernaryGoldbach.Helfgott.F 200 w := by
      unfold Helfgott.bandKernel TernaryGoldbach.Helfgott.F
      have h200 : (200 : ℝ) * Real.log w ≠ 0 := mul_ne_zero (by norm_num) hlog
      rw [Real.sinc_apply]
      simp [h200]
      field_simp [hlog, h200, Real.pi_ne_zero]
    rw [e1, e2]
  have hEta : Helfgott.etaPlus = TernaryGoldbach.Helfgott.etaPlus := by
    funext t
    unfold Helfgott.etaPlus TernaryGoldbach.Helfgott.etaPlus
    rw [hK t]
  have hG : TernaryGoldbach.MajorArcs.GRHUpTo (1 : DirichletCharacter ℂ 1) 500 := by
    intro ρ h0 h1 h2 h3
    have hp := WeakGoldbach.platt_grh_verification 1 (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one
    exact (hp.1 ⟨0, by norm_num⟩ (by norm_num)) ρ h0 h1 h2
      (h3.trans (by norm_num))
  have hx' : (4.9e26 : ℝ) ≤ x := by
    norm_num at hx ⊢
    exact hx
  simpa [hEta] using TernaryGoldbach.MajorArcs.prop_9_5_1 hx' hG
