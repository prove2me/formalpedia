-- Prove2me | solution 1 for GlobalTheory.NormDl.prim_subHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:21:45.413362+00:00
-- url     : https://prove2.me/submissions/d7d00aff-d57b-411e-a47f-e40ff4cfec34

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_34.hex_6c.Thm_GlobalTheory_NormDl_eOm_ne_zero
import Theorems.hex_91.hex_d6.Thm_GlobalTheory_NormDl_eOm_inv_mem
import Theorems.hex_e3.hex_10.Thm_GlobalTheory_NormDl_coeff_subHom
import Theorems.hex_2a.hex_72.Thm_GlobalTheory_NormDl_ig_subHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution {A : ValuationSubring Ω} (j : ℚ) (d : ℕ) [NeZero d] {φ : HahnSeries ℚ Ω} (h : Prim A φ) :
    Prim A (subHom ε j d φ) := by
  have h0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  obtain ⟨h1, r, hr0, hr⟩ := h
  refine ⟨ig_subHom ε j d h1, r / d, ?_, ?_⟩
  · rw [coeff_subHom, mul_div_cancel₀ _ h0]; exact mul_ne_zero (eOm_ne_zero ε _) hr0
  · rw [coeff_subHom, mul_div_cancel₀ _ h0, mul_inv]; exact mul_mem (eOm_inv_mem ε A _) hr
end GlobalTheory.NormDl
