-- Prove2me | solution 1 for GlobalTheory.FunObj.blockC_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:39.221791+00:00
-- url     : https://prove2.me/submissions/ed248e49-7869-4b52-88d0-2966d0cdaabe

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_37.hex_6e.Thm_GlobalTheory_FunObj_num_ga
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block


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
theorem _root_.solution {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ D.R.m) {x : ℚ} (hx : x ∈ (Γ).blockC i) :
    (Γ).a i < x ∧ x < (Γ).a i + (Γ).ga := by
  have e1 := abs_le.1 (abs_sub_le_of_mem_block hx)
  have e2 := abs_le.1 (num_nearMid D C τ i (mem_Icc.2 ⟨h1, h2⟩))
  rw [(Γ).mid_eq h1] at e2
  have e3 : ((Γ).s : ℚ) + 2 ≤ (Γ).ga := by exact_mod_cast num_ga D C
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
end GlobalTheory.FunObj
