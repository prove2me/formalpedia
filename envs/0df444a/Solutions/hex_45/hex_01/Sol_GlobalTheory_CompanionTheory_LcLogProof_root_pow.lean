-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcLogProof.root_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:45:08.16715+00:00
-- url     : https://prove2.me/submissions/7d4bbe1d-eba1-4203-9873-baa79bbe74c9

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_9b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemMulEqZero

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcLogProof
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LcLogProof
theorem _root_.solution (A : PAlg l) (n : ℕ) : A.oC (rootSeqInt l n) ^ l ^ n = 1 := by
  rw [← map_pow, show rootSeqInt l n ^ l ^ n = 1 from Subtype.ext (rootSeq_pow n), map_one]
end GlobalTheory.CompanionTheory.LcLogProof
