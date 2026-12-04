-- Prove2me | solution 1 for GlobalTheory.FunObj.isHC_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:39.184764+00:00
-- url     : https://prove2.me/submissions/1306f184-1750-4ea9-819e-a6d9e683113d

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_30.hex_92.Thm_GlobalTheory_FunObj_card_weightX
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_FunObj_inCoset_weightX
import Theorems.hex_d6.hex_54.Thm_GlobalTheory_FunObj_rankX_even
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {j n : ℕ} (hj : j ≤ D.R.m) (hn : n = rankX D j) : IsHC n (Node.par D C (.top j) τ) := by
  have he : entries (Node.par D C (.top j) τ) = (Γ).weightX j := entries_plus _
  have hr : IsRegular (Node.par D C (.top j) τ) := isRegular_plus _
  refine ⟨hr, ?_, ?_⟩
  · rw [← hr.card_entries, he, card_weightX D C τ hj, hn]
  · rw [he]
    intro x hx
    obtain ⟨y, rfl⟩ := inCoset_weightX D C τ x hx
    obtain ⟨u, hu⟩ := rankX_even D j
    refine ⟨y + 1 - u, ?_⟩
    rw [hn, hu]; push_cast; ring
end GlobalTheory.FunObj
