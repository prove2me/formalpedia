-- Prove2me | solution 2 for GlobalTheory.FormalPic.fcls_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:33.179079+00:00
-- url     : https://prove2.me/submissions/052982a2-1395-4272-aa10-689f26546d6b

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
theorem solution (c : FPic i) : ∃ L, fcls L = c := by
  obtain ⟨L, h⟩ := Quotient.exists_rep ((equivShrink _).symm c)
  exact ⟨L, (Equiv.eq_symm_apply _).1 h⟩
