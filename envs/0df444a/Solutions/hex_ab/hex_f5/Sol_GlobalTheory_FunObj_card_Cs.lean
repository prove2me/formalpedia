-- Prove2me | solution 1 for GlobalTheory.FunObj.card_Cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:01:40.647315+00:00
-- url     : https://prove2.me/submissions/ae71e7c8-6703-4303-8d91-f891b838bda8

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_83.hex_89.Thm_GlobalTheory_FunObj_blockC_bd
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) : ((Icc ((Γ).m - i + 1) (Γ).m).biUnion (Γ).blockC).card = i * sLen D := by
  have hm : (Γ).m = D.R.m := rfl
  rw [card_biUnion]
  · have : ∀ u ∈ Icc ((Γ).m - i + 1) (Γ).m, ((Γ).blockC u).card = sLen D := fun u _ => card_block _ _
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, smul_eq_mul, hm]
    congr 1
    omega
  · intro u hu v hv huv
    have hu := mem_Icc.1 hu
    have hv := mem_Icc.1 hv
    refine disjoint_left.2 fun x h1 h2 => ?_
    have b1 := blockC_bd D C τ (by omega) hu.2 h1
    have b2 := blockC_bd D C τ (by omega) hv.2 h2
    rcases lt_or_gt_of_ne huv with h | h <;> linarith [a_add_le (G := Γ) h, b1.1, b1.2, b2.1, b2.2]
end GlobalTheory.FunObj
