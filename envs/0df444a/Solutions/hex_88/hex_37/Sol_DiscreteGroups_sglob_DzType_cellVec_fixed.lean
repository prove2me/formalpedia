-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.cellVec_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:22.070875+00:00
-- url     : https://prove2.me/submissions/88252536-60e6-4491-a942-2d97edbf556f

import Mathlib
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Theorems.hex_5c.hex_ec.Thm_DiscreteGroups_sglob_DzType_cellFun_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
variable (hS1 : KOne k (Fin m) ≤ S)
  (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {s : GL (Fin m) k} (hs : s ∈ S) : psOne k m s (cellVec hS1 hS4) = cellVec hS1 hS4 :=
  Subtype.ext (Subtype.ext (funext fun g => cellFun_mul_right hS4 hs g))
end DiscreteGroups.sglob.DzType
