-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.ExpandW.be_pt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:59.770289+00:00
-- url     : https://prove2.me/submissions/d6662311-1224-40c9-918d-f70f8ca0719f

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Theorems.hex_a4.hex_33.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_be_zero_left
import Theorems.hex_dc.hex_d4.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_pt_sum_succ
import Theorems.hex_17.hex_7f.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_pt_sum_zero
import Theorems.hex_7e.hex_22.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_good_pt_sum
import Theorems.hex_bc.hex_cd.Thm_PI_UnitaryGroupMassFormula_PhGram_sAdd
import Theorems.hex_06.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhGram_sRefl
import Theorems.hex_dd.hex_e7.Thm_PI_UnitaryGroupMassFormula_PhGram_sTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram PI.UnitaryGroupMassFormula.PhGram.ExpandW
open PI.FglGram PI.UnitaryGroupMassFormula.PhGram
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]} {σ : Type}
namespace PI.UnitaryGroupMassFormula.PhGram.ExpandW
theorem _root_.solution (hGA : GoodAdd) (hBS : BiaddSub) {S : Set (ℂ_[p] × ℂ_[p])} (H : Hyps l ex ph S)
    {z : MvPowerSeries σ ℂ_[p]} (hz : Good z) {m : ℕ} (a : Fin m → MvPowerSeries σ ℂ_[p])
    (ha : ∀ j, Good (a j)) : Simeq (be l ex ph (pt ex (∑ j, lg l (a j))) z) (∑ j, be l ex ph (a j) z) := by
  induction m with
  | zero =>
    rw [pt_sum_zero H.data, be_zero_left H.data hz.1, Finset.univ_eq_empty, Finset.sum_empty]
    exact sRefl 0
  | succ m ih =>
    rw [pt_sum_succ H.data a (fun j => (ha j).1), Fin.sum_univ_castSucc]
    have hX := good_pt_sum hGA H (fun j => a (Fin.castSucc j)) (fun j => ha _)
    exact sTrans (hBS p l ex ph S H σ _ _ z hX (ha _) hz)
      (sAdd (ih (fun j => a (Fin.castSucc j)) (fun j => ha _)) (sRefl _))
end PI.UnitaryGroupMassFormula.PhGram.ExpandW
