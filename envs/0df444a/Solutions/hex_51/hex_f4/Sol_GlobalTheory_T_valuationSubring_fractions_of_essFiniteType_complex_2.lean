-- Prove2me | solution 2 for GlobalTheory.T.valuationSubring_fractions_of_essFiniteType_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:44.151637+00:00
-- url     : https://prove2.me/submissions/64a1d43d-3cf2-4b14-95f7-92d7fd65d82e

import Mathlib
import Definitions.hex_06.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringFractionsOfEssFiniteTypeComplex
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_44.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationSubringFractionsOfEssFiniteTypeComplexStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_98.hex_80.Thm_GlobalTheory_valuationSubring_fractions_of_essFiniteType
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (ψ : ℂ →+* L) (V : ValuationSubring L) (hψ : ∀ a, ψ a ∈ V), (ψ.codRestrict V hψ).EssFiniteType → ∃ s₀ : Finset L, (∀ x ∈ s₀, x ∈ V) ∧ ∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑s₀), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d := by
  first | exact @GlobalTheory.valuationSubring_fractions_of_essFiniteType | exact GlobalTheory.valuationSubring_fractions_of_essFiniteType | (intros; apply GlobalTheory.valuationSubring_fractions_of_essFiniteType <;> assumption)
end _root_.GlobalTheory.T
