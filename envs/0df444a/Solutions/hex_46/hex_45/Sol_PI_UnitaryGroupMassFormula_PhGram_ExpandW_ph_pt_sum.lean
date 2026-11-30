-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.ExpandW.ph_pt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:37:07.398263+00:00
-- url     : https://prove2.me/submissions/2009ad85-b816-4a5e-bfc5-e23511998700

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Theorems.hex_a6.hex_8f.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_phAt_zero
import Theorems.hex_dc.hex_d4.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_pt_sum_succ
import Theorems.hex_17.hex_7f.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_pt_sum_zero
import Theorems.hex_ac.hex_46.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_be_pt_sum
import Theorems.hex_c9.hex_0e.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_rhsBy_succ
import Theorems.hex_bc.hex_cd.Thm_PI_UnitaryGroupMassFormula_PhGram_sAdd
import Theorems.hex_06.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhGram_sRefl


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
    {m : ℕ} (a : Fin m → MvPowerSeries σ ℂ_[p]) (ha : ∀ j, Good (a j)) :
    Simeq (phAt ph (pt ex (∑ j, lg l (a j)))) (rhsBy l ex ph a) := by
  induction m with
  | zero =>
    rw [pt_sum_zero H.data, phAt_zero H.data]
    unfold rhsBy
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact sRefl 0
  | succ m ih =>
    rw [pt_sum_succ H.data a (fun j => (ha j).1), rhsBy_succ]
    have e : phAt ph (add l ex (pt ex (∑ j : Fin m, lg l (a (Fin.castSucc j)))) (a (Fin.last m))) =
        phAt ph (pt ex (∑ j : Fin m, lg l (a (Fin.castSucc j)))) + (phAt ph (a (Fin.last m)) +
          be l ex ph (pt ex (∑ j : Fin m, lg l (a (Fin.castSucc j)))) (a (Fin.last m))) := by
      unfold be
      ring
    rw [e]
    exact sAdd (ih (fun j => a (Fin.castSucc j)) (fun j => ha _))
      (sAdd (sRefl _) (be_pt_sum hGA hBS H (ha _) (fun j => a (Fin.castSucc j)) (fun j => ha _)))
end PI.UnitaryGroupMassFormula.PhGram.ExpandW
