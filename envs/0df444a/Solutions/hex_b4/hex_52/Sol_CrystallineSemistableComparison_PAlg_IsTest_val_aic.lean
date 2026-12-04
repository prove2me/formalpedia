-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.val_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:18:42.855686+00:00
-- url     : https://prove2.me/submissions/6fe33f8e-a54e-472b-bf8a-b82f9b8f24fd

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_2e.hex_47.Thm_CrystallineSemistableComparison_R_valuation_of_valuation_mod_square
import Theorems.hex_79.hex_1c.Thm_CrystallineSemistableComparison_R_aic_of_mod
import Theorems.hex_07.hex_fc.Thm_CrystallineSemistableComparison_PAlg_l_mem_nzd_U
import Theorems.hex_e5.hex_f7.Thm_CrystallineSemistableComparison_RL_untilt_valuation_mod_square
import Theorems.hex_d2.hex_a0.Thm_CrystallineSemistableComparison_RL_val_pow
import Theorems.hex_be.hex_96.Thm_GlobalTheory_CompanionTheory_PowComp_val_pow
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) : R.Val (l : A.U) ∧ R.Aic A.U := by
  obtain ⟨ϖ, e, h0, h1⟩ := RL.untilt_valuation_mod_square A h
  have hl := (Fact.out : l.Prime).ne_zero
  have : IsAdicComplete (Ideal.span {ϖ}) A.U := (RL.val_pow ϖ l hl).2 (e.symm ▸ A.completeU)
  have hv := R.valuation_of_valuation_mod_square ϖ h0
  have hz : ϖ ∈ nonZeroDivisors A.U := by
    have := A.l_mem_nzd_U
    rw [← e] at this
    obtain ⟨c, hc⟩ := dvd_pow_self ϖ hl
    rw [hc] at this
    exact (mul_mem_nonZeroDivisors.1 this).1
  exact ⟨e ▸ (RL.val_pow ϖ l hl).1.2 hv, R.aic_of_mod ϖ hz hv h1⟩
end IsTest
end CrystallineSemistableComparison.PAlg
