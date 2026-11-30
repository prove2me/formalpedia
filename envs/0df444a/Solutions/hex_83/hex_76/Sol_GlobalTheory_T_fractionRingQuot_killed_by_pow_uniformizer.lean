-- Prove2me | solution 1 for GlobalTheory.T.fractionRingQuot_killed_by_pow_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:19.669822+00:00
-- url     : https://prove2.me/submissions/5c8b237d-2bf1-4146-839a-24b9366e2663

import Mathlib
import Definitions.hex_46.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotKilledByPowUniformizer
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_d6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotKilledByPowUniformizerStatement
import Theorems.hex_15.hex_aa.Thm_GlobalTheory_ShapeNeg_ko_killed_by_pow_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}, Irreducible ϖ →
    ∀ x : Formalism.NG.KO O, ∃ n : ℕ, ϖ ^ n • x = 0 := by
  first | exact @GlobalTheory.ShapeNeg.ko_killed_by_pow_uniformizer | exact GlobalTheory.ShapeNeg.ko_killed_by_pow_uniformizer | (intros; apply GlobalTheory.ShapeNeg.ko_killed_by_pow_uniformizer <;> assumption)
end _root_.GlobalTheory.T
