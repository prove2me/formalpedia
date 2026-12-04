-- Prove2me | solution 1 for GlobalTheory.WtInterlace.min_weightX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:41.015796+00:00
-- url     : https://prove2.me/submissions/b9d575ad-8294-416c-a917-35d812651ae0

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_WtInterlace_low_mem_weightX
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_80.hex_04.Thm_GlobalTheory_FunObj_blockMPlus_bd
import Theorems.hex_1f.hex_44.Thm_GlobalTheory_FunObj_weightX_above
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_59.hex_b7.Thm_GlobalTheory_SignedHC_GridData_weightX_succ
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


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
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.WtInterlace
theorem _root_.solution {y : ℚ} (hy : y ∈ (Γ).weightX D.R.m) : -((Γ).e D.R.m : ℚ) - (D.R.t : ℚ) / 2 ≤ y := by
  have hm2 := D.R.two_le_m
  have hz := low_mem_weightX D C τ
  obtain ⟨j, hj⟩ : ∃ j, D.R.m = j + 1 := ⟨D.R.m - 1, by omega⟩
  have hz' : -((Γ).e D.R.m : ℚ) - (D.R.t : ℚ) / 2 ∈ (Γ).blockMPlus D.R.m := by
    have et : ((Γ).t : ℚ) = D.R.t := rfl
    refine mem_block.2 ⟨(Γ).t, by omega, ?_⟩
    push_cast
    rw [et]
    ring
  rw [hj] at hy hz' ⊢
  rw [GridData.weightX_succ] at hy
  rcases mem_union.1 hy with hy | hy
  · exact (weightX_above D C τ (j := j) (by omega) hy hz').le
  · exact (blockMPlus_bd D C τ hy).1
end GlobalTheory.WtInterlace
