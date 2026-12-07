-- Prove2me | solution 2 for CrystallineSemistableComparison.B.uJ_th
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:19:16.304735+00:00
-- url     : https://prove2.me/submissions/6c509283-1164-4b2e-8d29-e531c4961ae6

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
theorem solution (k : Bool) (A : PAlg l) (n : ℕ) (x : A.W) : uJ k A n (A.th x) = Ideal.Quotient.mk _ (A.toAcr n x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
