-- Prove2me | solution 2 for CrystallineSemistableComparison.PAlg.uToQ_th
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:36.262759+00:00
-- url     : https://prove2.me/submissions/3f95a3ed-021c-4623-b2d2-3dbe80904103

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
theorem solution (n : ℕ) (x : A.W) : A.uToQ n (A.th x) = Ideal.Quotient.mk _ (A.toAcr n x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
