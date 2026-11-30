-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_archNorms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:23.734247+00:00
-- url     : https://prove2.me/submissions/bb2a3db4-7d0e-4086-97a0-9578053aff8c

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Theorems.hex_bc.hex_ce.Thm_GlobalTheory_KeyPow_exists_isArchNorm
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_KeyPow_exists_keyPB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution (hU : ThetaUnifAV) {K : Type} [Field K] (x : KeyIn K) :
    ∃ nth nη : (K →+* ℂ) → ℝ, ∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ IsArchNorm x' (nth σ) (nη σ) := by
  choose x' hx' using fun σ : K →+* ℂ => exists_keyPB x σ
  choose nth nη h using fun σ => exists_isArchNorm hU (x' σ)
  exact ⟨nth, nη, fun σ => ⟨x' σ, hx' σ, h σ⟩⟩
end GlobalTheory.KeyPow
