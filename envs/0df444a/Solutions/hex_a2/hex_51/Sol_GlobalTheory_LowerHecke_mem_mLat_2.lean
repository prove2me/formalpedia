-- Prove2me | solution 2 for GlobalTheory.LowerHecke.mem_mLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:04.348789+00:00
-- url     : https://prove2.me/submissions/2a03ebc2-318f-4068-b81c-2c4ee1a45949

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.LowerHecke
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution {v : D → k} : v ∈ mLat k D ↔ ∀ i, valuation k (v i) < 1 := by 
  exact Iff.rfl
