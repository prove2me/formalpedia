-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobLc.frob_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:05:32.920141+00:00
-- url     : https://prove2.me/submissions/5a71bf18-4ed8-42aa-a648-da3f60ca8c06

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_16.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobIdem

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobLc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FrobLc
theorem _root_.solution (A : PAlg l) (e : A.A) (he : IsIdempotentElem e) : A.frob e = e := by
  change e ^ l = e
  have h := IsIdempotentElem.pow_succ_eq (l - 1) he
  rwa [Nat.sub_add_cancel (Fact.out : l.Prime).one_lt.le] at h
end GlobalTheory.CompanionTheory.FrobLc
