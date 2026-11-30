-- Prove2me | solution 1 for P2M_GlobalTheory_FinitePlacesCompare_localization_mono__a97d71d396e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:41:07.473831+00:00
-- url     : https://prove2.me/submissions/85cfde60-86e8-4ae5-b12c-345f8658f0d8

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_c1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledValuationFormula
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesCompare
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.ScaledValuationFormula
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace GlobalTheory.FinitePlacesCompare
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 K) W] (p : Ideal (𝓞 K)) [p.IsPrime]
    {L L' : Submodule (𝓞 K) W} (h : L ≤ L') : Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' := by
  rintro x ⟨s, hs, hx⟩
  exact ⟨s, hs, h hx⟩
end GlobalTheory.FinitePlacesCompare
