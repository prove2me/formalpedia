-- Prove2me | solution 1 for GlobalTheory.FunObj.disj_lows_Ms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:07:03.070077+00:00
-- url     : https://prove2.me/submissions/39779d53-0b8b-468a-abaa-ae829b78600d

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_55.hex_18.Thm_GlobalTheory_FunObj_num_be
import Theorems.hex_b9.hex_90.Thm_GlobalTheory_FunObj_num_eb
import Theorems.hex_cb.hex_a0.Thm_GlobalTheory_FunObj_num_b_le
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_FunObj_blockM_bd
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_SignedHC_GridData_mem_lows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution : Disjoint (Γ).lows ((Icc 1 (Γ).m).biUnion (Γ).blockM) := by
  have ht : (0 : ℚ) ≤ D.R.t := by positivity
  have hm : (Γ).m = D.R.m := rfl
  refine disjoint_left.2 fun x h0 h2 => ?_
  obtain ⟨l, h1, h1', rfl⟩ := GridData.mem_lows.1 h0
  obtain ⟨u, hu, h2⟩ := mem_biUnion.1 h2
  have hu := mem_Icc.1 hu
  obtain ⟨c1, c2⟩ := blockM_bd D C τ h2
  rcases le_or_gt l u with h | h
  · linarith [num_be D C τ hu.1 hu.2, num_b_le D C τ h1 h hu.2]
  · linarith [num_eb D C τ (l := u) hu.1 (by omega), num_b_le D C τ (i := u + 1) (j := l) (by omega) (by omega) (by omega)]
end GlobalTheory.FunObj
