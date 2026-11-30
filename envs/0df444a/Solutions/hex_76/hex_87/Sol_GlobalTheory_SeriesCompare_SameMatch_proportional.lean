-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.SameMatch.proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:11:00.693691+00:00
-- url     : https://prove2.me/submissions/7c7179dd-837f-47fc-8284-e6cf6566cd1f

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_c3.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_ThetaSum_hasSum
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
namespace GlobalTheory.SeriesCompare
namespace SameMatch
theorem _root_.solution {mt : Match N N' n} {w : TowerIso N N' n} (h : SameMatch mt w)
    (hs : ∀ j p, Summable (N.txT (n ^ j) p)) (hs' : ∀ j p, Summable (N'.txT (n ^ j) p)) : w.Proportional mt.c₀ :=
  fun j p => ⟨_, (hs j p).hasSum, by
    have := mt.tx j p _ ((h j p _).2 ((N'.qEq_equivalence _).refl _))
    rw [NumD.tx, NumD.tx] at this
    exact this ▸ (hs' j _).hasSum⟩
end SameMatch
end GlobalTheory.SeriesCompare
