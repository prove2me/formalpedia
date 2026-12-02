-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.conclusion_iff_withoutFirstConjunct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:53:59.54496+00:00
-- url     : https://prove2.me/submissions/27c0e77b-98f3-4d3b-b8bd-a61d72c2c2e3

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_49.hex_0b.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_partA_of_partAT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Formalism.MainNotions.BlochKatoReduction.Gen (SetHyp PsiOk partAT partC partD)
variable (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (N0 : D.ntw.Tw → ℕ)
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution : aux₃ D bkP N0 ↔ CurveIdealTorusProperties D bkP N0 := by
  constructor
  · intro h i hi hS eps' he F hF A0
    obtain ⟨Q, k', ψ', h1, _, h3, h4, h5, h6⟩ := h i hi hS eps' he F hF A0
    exact ⟨Q, k', ψ', h1, h3, h4, h5, h6⟩
  · intro h i hi hS eps' he F hF A0
    obtain ⟨Q, k', ψ', h1, h3, h4, h5, h6⟩ := h i hi hS eps' he F hF A0
    exact ⟨Q, k', ψ', h1, Formalism.MainNotions.BlochKatoReduction.Gen.partA_of_partAT (Formalism.MainNotions.BlochKatoReduction.pin bkP) i Q k' ψ' eps' h3, h3, h4, h5, h6⟩
end Formalism.MainNotions.LatticeVariant
