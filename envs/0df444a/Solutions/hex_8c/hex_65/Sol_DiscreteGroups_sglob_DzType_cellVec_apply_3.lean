-- Prove2me | solution 3 for DiscreteGroups.sglob.DzType.cellVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:32:18.843688+00:00
-- url     : https://prove2.me/submissions/685dcb21-b719-455e-87a5-c45ca36ddbe6

import Mathlib
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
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
theorem solution (g : GL (Fin m) k) : (cellVec hS1 hS4).1.1 g = cellFun S g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cellVec; try unfold cellFun; first | rfl | simp_all | ring | omega | grind | aesop)
