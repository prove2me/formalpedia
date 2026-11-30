-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.cellFun_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:58.73016+00:00
-- url     : https://prove2.me/submissions/16481370-9f9a-43dc-b4a5-4aa8c3ed700a

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Theorems.hex_f9.hex_17.Thm_DiscreteGroups_sglob_DzType_inCell_mul_left_iff
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_2c.hex_75.Thm_DiscreteGroups_sglob_DzType_cellFun_eq
import Theorems.hex_be.hex_67.Thm_DiscreteGroups_sglob_DzType_dl_mul
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
variable (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
include hS4
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (p₀ : parab k (eOne m)) (g : GL (Fin m) k) :
    cellFun S ((p₀ : GL (Fin m) k) * g) = dl p₀ * cellFun S g := by
  by_cases h : InCell S g
  · obtain ⟨p, y, hy, rfl⟩ := h
    have e : (p₀ : GL (Fin m) k) * (p * wRev k m * y) = ((p₀ * p : parab k (eOne m)) : GL (Fin m) k) * wRev k m * y := by
      simp only [Subgroup.coe_mul]; group
    rw [e, cellFun_eq hS4 _ hy, cellFun_eq hS4 _ hy, dl_mul, Units.val_mul]
  · have h' : ¬ InCell S ((p₀ : GL (Fin m) k) * g) := fun h' => h ((inCell_mul_left_iff p₀ g).1 h')
    rw [cellFun, dif_neg h', cellFun, dif_neg h, mul_zero]
end DiscreteGroups.sglob.DzType
