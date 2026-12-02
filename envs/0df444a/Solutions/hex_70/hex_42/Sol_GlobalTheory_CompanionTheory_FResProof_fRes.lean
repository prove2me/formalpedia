-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FResProof.fRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:14:52.99287+00:00
-- url     : https://prove2.me/submissions/44cd99f8-78af-420f-b8b4-e4b19bc433aa

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c8.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullSquare
import Theorems.hex_74.hex_f6.Thm_GlobalTheory_CompanionTheory_FResProof_square
import Theorems.hex_d0.hex_98.Thm_GlobalTheory_CompanionTheory_FResProof_et_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.FResProof
theorem _root_.solution : CrystallineSemistableComparison.E.EtNat → CrystallineSemistableComparison.E.FRes := by
  intro hE E hN l _ H r K M C _ G n i j x
  exact (GlobalTheory.CompanionTheory.FResProof.square hN H r M G n j _).trans
    (congrArg _ (GlobalTheory.CompanionTheory.FResProof.et_restrict hE E.gen H r M G n i j x))
end GlobalTheory.CompanionTheory.FResProof
