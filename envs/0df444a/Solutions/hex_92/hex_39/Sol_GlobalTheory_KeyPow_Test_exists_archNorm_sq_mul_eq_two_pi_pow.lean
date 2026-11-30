-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.exists_archNorm_sq_mul_eq_two_pi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:02.863898+00:00
-- url     : https://prove2.me/submissions/11479783-d8be-4d30-b509-8e38e31cee37

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Theorems.hex_1d.hex_7f.Thm_GlobalTheory_KeyPow_Test_exists_classical
import Theorems.hex_bc.hex_ce.Thm_GlobalTheory_KeyPow_exists_isArchNorm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution (H : TorusAlgebraic) (hU : ThetaUnifAV) (h : KeyFormulaPow) (g : ℕ) (hg : 1 ≤ g) :
    ∃ (x : KeyIn ℂ) (nth nη : ℝ), x.P.g = g ∧ IsArchNorm x nth nη ∧ nth ^ 2 * nη = (2 * Real.pi) ^ g := by
  obtain ⟨N, hN, κ, -, -, -, hK, hA⟩ := h
  obtain ⟨x, u, τ, rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_classical H g hg (1 / 2) (1 / 2) (Or.inr rfl) (Or.inr rfl)
  have e := hK x u τ _ _ h₁ h₂ (fun _ => Or.inr rfl) (fun _ => Or.inr rfl) h₃ h₄ h₅ h₆
  obtain ⟨nth, nη, hn⟩ := exists_isArchNorm hU x
  refine ⟨x, nth, nη, rfl, hn, ?_⟩
  obtain ⟨u, Hm, W, χ, θ, Fd, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := hn
  have f := hA x u Hm W χ θ Fd _ _ a₁ a₂ a₃ a₄ a₅ a₆ a₇
  have p : 0 ≤ nη := a₇ ▸ by positivity
  have hn := hN x.P.g
  have := Real.pi_pos
  refine (pow_left_inj₀ (by positivity) (by positivity) (show 2 * N x.P.g ≠ 0 by omega)).1 ?_
  rw [e, Units.val_one, norm_one, _root_.one_mul] at f
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (2 * N x.P.g) = 4 * N x.P.g by ring, f]
  congr 1
  ring
end GlobalTheory.KeyPow.Test
