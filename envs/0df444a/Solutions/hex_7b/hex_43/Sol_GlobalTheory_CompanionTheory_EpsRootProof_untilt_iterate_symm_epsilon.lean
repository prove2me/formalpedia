-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsRootProof.untilt_iterate_symm_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:52.130455+00:00
-- url     : https://prove2.me/submissions/b208f95c-27da-453f-9856-244ed4554da0

import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltIterateSymmEpsilon
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_CompanionTheory_EpsRootProof_iterate_symm_ofCompatible
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsRootProof
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.CompanionTheory.EpsRootProof
theorem _root_.solution (n : ℕ) :
    PreTilt.untilt (((_root_.frobeniusEquiv (Ob l) l).symm^[n]) (epsilon l)) = rootSeqInt l n := by
  rw [epsilon, iterate_symm_ofCompatible, IsPerfectoidField.untilt_ofCompatible, zero_add]
end GlobalTheory.CompanionTheory.EpsRootProof
