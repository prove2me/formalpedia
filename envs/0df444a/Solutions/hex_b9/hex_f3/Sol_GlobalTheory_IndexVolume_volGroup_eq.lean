-- Prove2me | solution 1 for GlobalTheory.IndexVolume.volGroup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:29:50.770894+00:00
-- url     : https://prove2.me/submissions/2f2b549b-89e6-4b0e-89c6-5153e0ca601e

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
import Theorems.hex_c7.hex_7d.Thm_GlobalTheory_IndexVolume_groupSet_eq
import Theorems.hex_57.hex_21.Thm_GlobalTheory_IndexVolume_measureReal_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
namespace GlobalTheory.IndexVolume
theorem _root_.solution (hν : ν (𝒪[F] : Set F) = 1) {n : Type} [Fintype n] [DecidableEq n]
    {H : Subgroup (GL n 𝒪[F])} (hH : princ 𝒪[F] n ≤ H) :
    volGroup ν H = Nat.card (bar H) / resCard F ^ (Fintype.card n * Fintype.card n) := by
  rw [volGroup, groupSet_eq hH, measureReal_pre ν hν]
end GlobalTheory.IndexVolume
