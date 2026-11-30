-- Prove2me | solution 1 for GlobalTheory.IndexVolume.measurableSet_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:29.210386+00:00
-- url     : https://prove2.me/submissions/048f5a04-b606-4caa-abda-4f2e8780d881

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_IndexVolume_measurableSet_pre_singleton
import Theorems.hex_fc.hex_fb.Thm_GlobalTheory_IndexVolume_pre_eq_iUnion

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
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n 𝓀[F])) :
    MeasurableSet (pre S) := by
  have : Finite (Matrix m n 𝓀[F]) := inferInstanceAs (Finite (m → n → 𝓀[F]))
  rw [pre_eq_iUnion]
  exact MeasurableSet.iUnion fun B => measurableSet_pre_singleton _
end GlobalTheory.IndexVolume
