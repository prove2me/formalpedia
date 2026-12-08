-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.DualCosets.inDual_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:08:47.097467+00:00
-- url     : https://prove2.me/submissions/c5ce2ac6-2a78-4377-8443-91a265f26d5b

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_bd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum InDual Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm GlobalTheory.FinPl.Comm.DualCosets
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.Comm.DualCosets
theorem _root_.solution {L : Submodule 𝒪[k] (n → k)} {η : n → k} (h : InDual L η) (s : 𝒪[k]) :
    InDual L (s • η) := by
  intro y hy
  rw [smul_dotProduct, Algebra.smul_def]
  exact mul_mem s.2 (h y hy)
end GlobalTheory.FinPl.Comm.DualCosets
