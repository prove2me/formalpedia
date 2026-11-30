-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Conj.star_expCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:34.653421+00:00
-- url     : https://prove2.me/submissions/e8de690b-3f04-4fa5-a1a1-b3904933f19e

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Conj
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.Regular
variable {n a : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Conj
theorem _root_.solution (w : Fin n → ℂ) : star (expCover a w) = expCover a (star w) := by
  funext k
  simp only [expCover, Pi.star_apply]
  split_ifs
  · simp [Complex.exp_conj]
  · rfl
end GlobalTheory.CompanionTheory.Ar.Flat.Conj
