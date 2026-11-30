-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.normSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:37:23.587989+00:00
-- url     : https://prove2.me/submissions/28f5b8ac-cd1f-4407-b566-dbd138c6a901

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Theorems.hex_b1.hex_bf.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_mulBy
import Theorems.hex_d8.hex_b9.Thm_PI_UnitaryGroupMassFormula_PhGram_subst_phAt
import Theorems.hex_b9.hex_29.Thm_PI_UnitaryGroupMassFormula_PhGram_subst_mulBy
import Theorems.hex_c1.hex_ed.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_X
import Theorems.hex_a5.hex_6a.Thm_PI_UnitaryGroupMassFormula_PhGram_hasSubst_good
import Theorems.hex_40.hex_76.Thm_PI_UnitaryGroupMassFormula_PhGram_sSubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
section Exact
variable {σ τ : Type*}
variable {l ex ph : PowerSeries ℂ_[p]}
variable {s : τ → MvPowerSeries σ ℂ_[p]}
private theorem subst_C_mul_gram_substitution_integral (hs : MvPowerSeries.HasSubst s) (c : ℂ_[p])
    (f : MvPowerSeries τ ℂ_[p]) :
    MvPowerSeries.subst s (MvPowerSeries.C c * f) = MvPowerSeries.C c * MvPowerSeries.subst s f := by
  rw [← MvPowerSeries.coe_substAlgHom hs, map_mul]
  congr 1
  exact (MvPowerSeries.substAlgHom hs).commutes c
end Exact
end PI.UnitaryGroupMassFormula.PhGram
end
end

set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution : NormSub := by
  intro p _ l ex ph S H σ α hα a ha
  have hsG : ∀ i : Unit, Good ((fun _ : Unit => a) i) := fun _ => ha
  have hs := hasSubst_good hsG
  have h := sSubst (fun _ : Unit => a) hsG (H.norm α hα)
  have e : MvPowerSeries.subst (fun _ : Unit => a) (Xv () : MvPowerSeries Unit ℂ_[p]) = a :=
    MvPowerSeries.subst_X hs ()
  rw [subst_phAt hs (cc_mulBy H.data α.1 (cc_X ())), subst_mulBy H.data hs α.1 (cc_X ()),
    subst_C_mul_gram_substitution_integral hs, subst_phAt hs (cc_X ()), e] at h
  exact h
end PI.UnitaryGroupMassFormula.PhGram
