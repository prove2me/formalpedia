-- Prove2me | solution 1 for GlobalTheory.ZetaDenom.exists_isZetaValues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:33:15.443792+00:00
-- url     : https://prove2.me/submissions/2870280d-b79f-408b-9091-8206106362a2

import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_52.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesMinPadicValBoundStatement
import Definitions.hex_40.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLeStatement
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionMulPrimeWideIndicatorStatement
import Definitions.hex_7d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIffStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquivStatement
import Definitions.hex_1c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatInPadicIntegersOfTwistedDifferenceStatement
import Definitions.hex_96.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorExponentLeOfIntegralStatement
import Definitions.hex_f7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormulaStatement
import Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
import Definitions.hex_00.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorsCMFieldOfSiegelKlingenDel
import Theorems.hex_87.hex_32.Thm_GlobalTheory_ZetaDenom_isRayL_top_iff
import Theorems.hex_89.hex_32.Thm_GlobalTheory_ZetaDenom_isRayFun_wideInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ZetaDenom
namespace GlobalTheory.ZetaDenom
theorem _root_.solution (h : GlobalTheory.Published.SiegelKlingen) (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ)
    (hk : 1 ≤ k) : ∃ z : ClassGroup (𝓞 F) → ℚ, IsZetaValues k z := by
  have : ∀ C : ClassGroup (𝓞 F), ∃ r : ℚ, ∃ Z : ℂ → ℂ, IsClassZeta C Z ∧ Z (1 - (k : ℂ)) = (r : ℂ) := by
    intro C
    obtain ⟨L, hL, hv⟩ := h F ⊤ top_ne_bot (wideInd C) (isRayFun_wideInd _ C)
    obtain ⟨r, hr⟩ := hv k hk
    exact ⟨r, L, (isRayL_top_iff C L).1 hL, hr⟩
  choose z hz using this
  exact ⟨z, hz⟩
end GlobalTheory.ZetaDenom
