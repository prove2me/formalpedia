-- Prove2me | solution 2 for GlobalTheory.ThetaReal.nsmul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:57.417366+00:00
-- url     : https://prove2.me/submissions/6373f957-e376-45ed-b0ab-b83220eb9d6c

import Mathlib
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueOfBasis
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaReal
theorem solution {κ : Type} (M : ℕ) (a : κ → ZMod M) : M • a = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
