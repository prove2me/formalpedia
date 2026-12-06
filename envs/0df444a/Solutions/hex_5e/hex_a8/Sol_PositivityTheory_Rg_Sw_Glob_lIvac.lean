-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.lIvac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:12.068537+00:00
-- url     : https://prove2.me/submissions/572cc666-9df3-41b5-bcbc-73c85f0e3870

import Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
import Definitions.hex_b1.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVac
import Theorems.hex_a8.hex_8f.Thm_PositivityTheory_Rg_Sw_Glob_Vac_bigcell
import Theorems.hex_7e.hex_56.Thm_PositivityTheory_Rg_Sw_Glob_Vac_continuous_vacuum_section
import Theorems.hex_a3.hex_29.Thm_PositivityTheory_Rg_Sw_Glob_Vac_dense_cell
import Theorems.hex_d2.hex_7f.Thm_PositivityTheory_Rg_Sw_Glob_Vac_secN_eval
import Theorems.hex_9d.hex_de.Thm_PositivityTheory_Rg_Sw_Glob_Vac_vacuum_section_big_cell
import Theorems.hex_df.hex_81.Thm_PositivityTheory_Rg_Sw_Glob_Vac_vacuum_section_mul_parabolic
import Theorems.hex_ca.hex_ee.Thm_PositivityTheory_Rg_Sw_Glob_Vac_weight_factor_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open Vac
theorem solution : LIvac := by
  intro m n ε c t p q e hc hpq S C hS h1 hy hcell
  have hα : ((-Complex.I) ^ n) ^ (-(p : ℤ)) * (Complex.I ^ n) ^ (-(q : ℤ)) ≠ 0 := by
    apply mul_ne_zero <;> apply zpow_ne_zero <;> apply pow_ne_zero <;> simp
  have key : ∀ g : GR n, (toBlocks₂₁ (mR g)).det ≠ 0 →
      S g = (C * ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) ^ (p + q) /
        (((-Complex.I) ^ n) ^ (-(p : ℤ)) * (Complex.I ^ n) ^ (-(q : ℤ)))) * F0 p q e g := by
    intro g hg
    obtain ⟨y, h, b, hy0, hb, hh, rfl⟩ := bigcell g hg
    rw [hy y h hy0, hcell h b hb hh, secN_eval ε c t p q hc hpq b hb, vacuum_section_mul_parabolic p q e y h hy0,
      vacuum_section_big_cell p q e h b hh, mul_zpow, mul_zpow]
    field_simp
  have hall : ∀ g, S g = (C * ((Real.pi : ℂ) ^ n / (c : ℂ) ^ n) ^ (p + q) /
        (((-Complex.I) ^ n) ^ (-(p : ℤ)) * (Complex.I ^ n) ^ (-(q : ℤ)))) * F0 p q e g := by
    intro g
    exact congrFun (Continuous.ext_on dense_cell hS (continuous_const.mul (continuous_vacuum_section p q e)) key) g
  have hlam := hall 1
  rw [h1, weight_factor_one, mul_one] at hlam
  intro g
  rw [hall g, ← hlam, one_mul]
