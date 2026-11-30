-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.exists_eq_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:27:46.27418+00:00
-- url     : https://prove2.me/submissions/10bbacd2-64b9-4d49-9e2a-96169aea2ac1

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.ThetaCompare
variable {g : ℕ}
namespace GlobalTheory.ThetaCompare
theorem _root_.solution {c : Fin g → ℂ} (hc : ∀ k, c k = 0 ∨ c k = 1 / 2) :
    ∃ p : Fin g → ℤ, (∀ k, p k = 0 ∨ p k = 1) ∧ c = fun k => (((p k : ℝ) / 2 : ℝ) : ℂ) := by
  have : ∀ k, ∃ p : ℤ, (p = 0 ∨ p = 1) ∧ c k = (((p : ℝ) / 2 : ℝ) : ℂ) := fun k => by
    rcases hc k with h | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨1, Or.inr rfl, by simp [h]⟩
  choose p hp hp' using this
  exact ⟨p, hp, funext hp'⟩
end GlobalTheory.ThetaCompare
