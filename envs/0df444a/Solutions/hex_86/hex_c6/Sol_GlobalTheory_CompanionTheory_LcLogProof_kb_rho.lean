-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcLogProof.kb_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:45:03.990016+00:00
-- url     : https://prove2.me/submissions/10a085bb-f838-4a6c-98f8-909b4999eb33

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_9b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemMulEqZero
import Theorems.hex_f1.hex_ca.Thm_CrystallineSemistableComparison_PAlg_cToUg_coe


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
theorem _root_.solution (r : Roots l) (A : PAlg l) (n : ℕ) :
    kb A (r.ρ n).1 = algebraMap A.U A.Ug (A.oC (rootSeqInt l n)) := by
  show A.cToUg (clToC l (r.ρ n).1) = _
  rw [r.hρ]
  exact A.cToUg_coe (rootSeqInt l n)
end GlobalTheory.CompanionTheory.LcLogProof
