-- Prove2me | solution 1 for GlobalTheory.WtInterlace.block_succ_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:49.875463+00:00
-- url     : https://prove2.me/submissions/fdc9eaa8-a817-47a8-bbf8-d6a3f3b7483b

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlace
open Finset GlobalTheory.SignedHC
theorem solution (c : ℚ) (n : ℕ) : TPar.block c (n + 1) = TPar.block (c + 1 / 2) n ∪ {c - (n : ℚ) / 2} := by
  ext x
  simp only [mem_union, mem_singleton, mem_block]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with rfl | h
    · right; push_cast; ring
    · left; exact ⟨a, h, by push_cast; ring⟩
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨a, by omega, by push_cast; ring⟩
    · exact ⟨n, by omega, by push_cast; ring⟩
