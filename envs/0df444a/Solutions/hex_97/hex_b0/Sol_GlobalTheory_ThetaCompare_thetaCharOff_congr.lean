-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.thetaCharOff_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:06.738849+00:00
-- url     : https://prove2.me/submissions/1a7f8c3c-6504-41fc-9f53-fa916a2a2875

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
theorem _root_.solution {S : Finset (Fin g)} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {a : Fin g → ℂ}
    (ha : ∀ k ∈ S, a k = 0) (hτ : ∀ k ∉ S, ∀ i, τ i k = τ' i k) (b z : Fin g → ℂ) :
    thetaCharOff S τ a b z = thetaCharOff S τ' a b z := by
  refine tsum_congr fun n => ?_
  have : τ *ᵥ ((fun i => (n.1 i : ℂ)) + a) = τ' *ᵥ ((fun i => (n.1 i : ℂ)) + a) := by
    funext i
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ S
    · simp [n.2 k hk, ha k hk]
    · simp only [hτ k hk i]
  rw [this]
end GlobalTheory.ThetaCompare
