-- Prove2me | solution 1 for GlobalTheory.T.witt_acris_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:27.292582+00:00
-- url     : https://prove2.me/submissions/9fb607ca-9e3d-439a-948b-d53e4410a7f0

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
import Theorems.hex_29.hex_61.Thm_GlobalTheory_CompanionTheory_FlatW_flat_AW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K), Module.Flat (WittVector l r.k) (CrystallineSemistableComparison.Pb.AW r) := by
  first | exact @GlobalTheory.CompanionTheory.FlatW.flat_AW | exact GlobalTheory.CompanionTheory.FlatW.flat_AW | (intros; apply GlobalTheory.CompanionTheory.FlatW.flat_AW <;> assumption)
end _root_.GlobalTheory.T
