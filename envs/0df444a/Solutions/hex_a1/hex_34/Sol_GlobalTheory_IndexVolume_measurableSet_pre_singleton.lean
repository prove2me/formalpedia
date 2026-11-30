-- Prove2me | solution 1 for GlobalTheory.IndexVolume.measurableSet_pre_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:42:15.782258+00:00
-- url     : https://prove2.me/submissions/e8f7c678-01e1-4f20-9267-c007d37dd44f

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
import Theorems.hex_ff.hex_6b.Thm_GlobalTheory_IndexVolume_isClosed_cell
import Theorems.hex_c2.hex_95.Thm_GlobalTheory_IndexVolume_pre_singleton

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
omit [ν.IsAddHaarMeasure]
namespace GlobalTheory.IndexVolume
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] (B : Matrix m n 𝓀[F]) :
    MeasurableSet (pre {B}) := by
  rw [pre_singleton]
  exact MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => (isClosed_cell _).measurableSet
end GlobalTheory.IndexVolume
