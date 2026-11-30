-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_isArchNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:12:34.256054+00:00
-- url     : https://prove2.me/submissions/064ad1af-9f9d-4d1c-8226-3b05f0dedd08

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_KeyPow_exists_isAddFundamentalDomain
import Theorems.hex_ee.hex_07.Thm_GlobalTheory_KeyPow_exists_isFn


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
theorem _root_.solution (hU : ThetaUnifAV) (x : KeyIn ℂ) : ∃ nth nη, IsArchNorm x nth nη := by
  obtain ⟨u, Hm, χ, -, hA, hR, hd, -⟩ := hU x.P x.rig x.rig_gen
  choose W hW using fun i => (hd _ (x.basis.1 i)).exists
  obtain ⟨θ, hθ⟩ := exists_isFn x.P.isLB u x.th
  obtain ⟨Fd, hF⟩ := exists_isAddFundamentalDomain u
  exact ⟨_, _, u, Hm, W, χ, θ, Fd, hA, hR, hθ, hW, hF, rfl, rfl⟩
end GlobalTheory.KeyPow
