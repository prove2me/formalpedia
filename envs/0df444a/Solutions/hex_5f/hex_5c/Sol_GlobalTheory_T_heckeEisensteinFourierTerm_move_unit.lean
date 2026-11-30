-- Prove2me | solution 1 for GlobalTheory.T.heckeEisensteinFourierTerm_move_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T21:12:31.383658+00:00
-- url     : https://prove2.me/submissions/b22144df-03d0-4376-965a-2d38b7b532d5

import Mathlib
import Definitions.hex_34.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEisensteinFourierTermMoveUnit
import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEisensteinFourierTermMoveUnitStatement
import Theorems.hex_24.hex_5c.Thm_GlobalTheory_HeckeTwoUnit_fTerm_unit_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (σ : ℂ) (z : Emb F → ℂ) (b ν : F) (ε : (𝓞 F)ˣ),
    fTerm σ z (((ε : 𝓞 F) : F) * b) ν = fTerm σ z b (((ε : 𝓞 F) : F) * ν) := by
  first | exact @GlobalTheory.HeckeTwoUnit.fTerm_unit_move | exact GlobalTheory.HeckeTwoUnit.fTerm_unit_move | (intros; apply GlobalTheory.HeckeTwoUnit.fTerm_unit_move <;> assumption)
end _root_.GlobalTheory.T
