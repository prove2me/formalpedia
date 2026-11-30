-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.im_posDef_of_hermForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:04.541918+00:00
-- url     : https://prove2.me/submissions/1bd506d4-3500-4999-b050-1f929aeb0b2e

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
theorem _root_.solution {M τ : Matrix (Fin g) (Fin g) ℂ} (hM : M.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm M z z).re)
    (h1 : ∀ j k, (hermForm M (Pi.single j 1) (Pi.single k 1)).im = 0)
    (h2 : ∀ j k, (hermForm M (τ *ᵥ Pi.single j 1) (Pi.single k 1)).im = if j = k then 1 else 0) :
    (τ.map Complex.im).PosDef := by
  have hs : ∀ k : Fin g, star (Pi.single k 1 : Fin g → ℂ) = Pi.single k 1 := fun k => by
    rw [← Pi.single_star, star_one]
  have h1' : ∀ j k, (M j k).im = 0 := fun j k => by simpa [hermForm, hs] using h1 j k
  have hG : (M.map Complex.re).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
    · ext j k
      simpa using congrArg Complex.re (hM.apply j k)
    · have h0 : (fun i => (x i : ℂ)) ≠ 0 := fun h => hx (funext fun i => by simpa using congrFun h i)
      refine (hpos _ h0).trans_eq ?_
      simp [hermForm, dotProduct, mulVec, Complex.re_sum, Complex.im_sum, h1']
  have hY : (τ.map Complex.im)ᵀ * M.map Complex.re = 1 := by
    ext j k
    rw [one_apply, ← h2 j k]
    simp [hermForm, hs, dotProduct, mul_apply, Complex.im_sum, h1']
  have := hG.inv.transpose
  rwa [inv_eq_left_inv hY, transpose_transpose] at this
end GlobalTheory.ThetaCompare
