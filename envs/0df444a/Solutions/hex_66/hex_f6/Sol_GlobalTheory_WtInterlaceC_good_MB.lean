-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.good_MB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:31.62119+00:00
-- url     : https://prove2.me/submissions/5d6b01fb-9052-475a-b30d-f568568cf1b7

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_24.hex_51.Thm_GlobalTheory_WtInterlaceC_Good_union
import Theorems.hex_ec.hex_d3.Thm_GlobalTheory_WtInterlaceC_block_le
import Theorems.hex_91.hex_23.Thm_GlobalTheory_WtInterlaceC_block_succ_top
import Theorems.hex_af.hex_16.Thm_GlobalTheory_WtInterlaceC_good_blocks
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_WtInterlaceC_good_pair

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
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC
theorem solution (e b : ℚ) (t : ℕ) (hb : e + (t : ℚ) / 2 < b) :
    Good (-1) 0 0 (TPar.block e (t + 1)) ({b} ∪ TPar.block e t) := by
  rw [block_succ_top]
  have h2 := good_blocks t (e - 1 / 2)
  rw [sub_add_cancel] at h2
  have h := (good_pair hb).union h2 ?_ (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  · rwa [add_zero] at h
  · intro x hx y hy
    simp only [mem_union, mem_singleton] at hx
    have : y ≤ e + ((t : ℚ) - 1) / 2 := by
      rcases mem_union.1 hy with hy | hy
      · have := block_le hy; linarith
      · exact block_le hy
    rcases hx with rfl | rfl <;> linarith
