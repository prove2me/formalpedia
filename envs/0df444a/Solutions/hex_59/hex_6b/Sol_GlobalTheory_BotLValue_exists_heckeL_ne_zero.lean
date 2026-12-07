-- Prove2me | solution 1 for GlobalTheory.BotLValue.exists_heckeL_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:24.005548+00:00
-- url     : https://prove2.me/submissions/9e63b7c0-9da1-473f-86ec-12b21819167e

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_10.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialHeckeLFunctionSquareEqPrimitive
import Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
import Definitions.hex_05.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityType
import Definitions.hex_1c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponent
import Theorems.hex_32.hex_50.Thm_GlobalTheory_BotLValue_gamma_ne_zero
import Theorems.hex_2f.hex_f9.Thm_GlobalTheory_BotLValue_exists_isHeckeL_of_completed
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3d.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_ne_zero_nat
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_HeckeStrip_completedLBoundedInStrips
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3b.hex_99.Thm_GlobalTheory_LValNe_archFactor_ne_zero
import Theorems.hex_59.hex_8b.Thm_GlobalTheory_LValNe_completed_eq
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_Published_HeckeFEModel_hasInf_inv
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_Published_HeckeFEModel_isUnitary_inv
import Theorems.hex_00.hex_87.Thm_GlobalTheory_Published_HeckeFEModel_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BotLValue
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
namespace GlobalTheory.BotLValue
theorem _root_.solution (hFE : GlobalTheory.Published.HeckeFunctionalEquationAbs) [IsTotallyComplex E]
    {φ : I → E →+* ℂ} (hφ : IsCMType φ) {χ : HChar E} {n : I → ℤ} (hu : IsUnitary χ)
    (hi : Formalism.L2.Host.HChar.HasInf χ φ n) (hn : ∃ i, n i ≠ 0) :
    ∃ L, IsHeckeL χ L ∧ ∀ s : ℤ, (∀ i, 0 < 2 * s + |n i|) → L s ≠ 0 := by
  have hB := GlobalTheory.HeckeStrip.completedLBoundedInStrips
  have hn' : ∃ i, -n i ≠ 0 := hn.imp fun i h => neg_ne_zero.2 h
  have hi' := GlobalTheory.Published.HeckeFEModel.hasInf_inv hi
  have hu' := GlobalTheory.Published.HeckeFEModel.isUnitary_inv hu
  obtain ⟨Λ, hΛ, -⟩ := hB E I φ hφ χ n hu hi hn
  obtain ⟨Λ', hΛ', -⟩ := hB E I φ hφ χ⁻¹ (fun i => -n i) hu' hi' hn'
  obtain ⟨L, hL⟩ := exists_isHeckeL_of_completed hΛ
  obtain ⟨L', hL'⟩ := exists_isHeckeL_of_completed hΛ'
  refine ⟨L, hL, fun s hs => ?_⟩
  rcases le_or_gt 1 s with h1 | h1
  · have e : ((s.toNat : ℕ) : ℂ) = (s : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [← e]
    exact hL.ne_zero_nat hu (by omega)
  have g1 : ∀ i, Complex.Gamma ((1 - (s : ℂ)) + ((|-n i| : ℤ) : ℂ) / 2) ≠ 0 := fun i => gamma_ne_zero (by
    have h0 : (0 : ℝ) ≤ ((|-n i| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (-n i)
    have h2 : (s : ℝ) < 1 := by exact_mod_cast h1
    rw [Complex.sub_re, Complex.one_re, Complex.intCast_re]
    linarith)
  have hL1 : L' (1 - (s : ℂ)) ≠ 0 := by
    have e : (((1 - s).toNat : ℕ) : ℂ) = 1 - (s : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [← e]
    exact hL'.ne_zero_nat hu' (by omega)
  have hΛ'1 : Λ' (1 - (s : ℂ)) ≠ 0 := by
    rw [GlobalTheory.LValNe.completed_eq hΛ' hL' g1]
    exact mul_ne_zero (GlobalTheory.LValNe.archFactor_ne_zero g1) hL1
  have hΛs : Λ s ≠ 0 := fun h0 => hΛ'1 ((GlobalTheory.Published.HeckeFEModel.zero_iff hFE hφ hu hi hn hΛ hΛ' s).1 h0)
  have g0 : ∀ i, Complex.Gamma ((s : ℂ) + ((|n i| : ℤ) : ℂ) / 2) ≠ 0 := fun i => gamma_ne_zero (by
    rw [Complex.intCast_re]
    exact_mod_cast hs i)
  rw [GlobalTheory.LValNe.completed_eq hΛ hL g0] at hΛs
  exact right_ne_zero_of_mul hΛs
end GlobalTheory.BotLValue
