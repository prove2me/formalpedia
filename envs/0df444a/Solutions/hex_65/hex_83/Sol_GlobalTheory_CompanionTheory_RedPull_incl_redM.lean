-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedPull.incl_redM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:54.351072+00:00
-- url     : https://prove2.me/submissions/c40d747a-2597-4af7-99d7-99c14ab8d6eb

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_e5.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsEqOfEq
import Definitions.hex_30.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InclRedM
import Theorems.hex_6f.hex_8a.Thm_CrystallineSemistableComparison_Pb_incl_std
import Theorems.hex_a4.hex_5a.Thm_GlobalTheory_CompanionTheory_RedPull_sq_toSq
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedPull
namespace GlobalTheory.CompanionTheory.RedPull
theorem _root_.solution : ∀ {b : Base} {L : b.Fun} {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r : Option ℤ) (c : b.R) (j : ℕ) (z : HO Q j),
    ((incl h).sq (a := IdF.top _) (a' := IdF.top _) (fun _ _ _ => trivial) (incl_std h r c)).pull j (redM Q r c j z) =
      redM Q' r c j ((incl h).o.pull j z) := by
  intro b L Q Q' h r c j z
  exact sq_toSq (incl h) _ _ (fun _ _ _ => trivial) (incl_std h r c) j z
end GlobalTheory.CompanionTheory.RedPull
