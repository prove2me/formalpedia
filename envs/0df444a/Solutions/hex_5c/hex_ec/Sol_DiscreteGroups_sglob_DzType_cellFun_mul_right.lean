-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.cellFun_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:43.434008+00:00
-- url     : https://prove2.me/submissions/028db2a2-124e-4179-9d8f-d63bee69cb0d

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Theorems.hex_09.hex_20.Thm_DiscreteGroups_sglob_DzType_inCell_mul_right_iff
import Theorems.hex_2c.hex_75.Thm_DiscreteGroups_sglob_DzType_cellFun_eq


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
variable (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
include hS4
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {s : GL (Fin m) k} (hs : s ∈ S) (g : GL (Fin m) k) :
    cellFun S (g * s) = cellFun S g := by
  by_cases h : InCell S g
  · obtain ⟨p, y, hy, rfl⟩ := h
    have e : (p : GL (Fin m) k) * wRev k m * y * s = p * wRev k m * (y * s) := by group
    rw [e, cellFun_eq hS4 _ (S.mul_mem hy hs), cellFun_eq hS4 _ hy]
  · rw [cellFun, dif_neg (fun h' => h ((inCell_mul_right_iff hs g).1 h')), cellFun, dif_neg h]
end DiscreteGroups.sglob.DzType
