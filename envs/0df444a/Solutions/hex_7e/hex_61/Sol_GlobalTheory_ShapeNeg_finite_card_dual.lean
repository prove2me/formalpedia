-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.finite_card_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:48.978796+00:00
-- url     : https://prove2.me/submissions/7e66b582-58a2-4a24-9072-cd8404490387

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_fd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuotStatement
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2LevelRepOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
namespace GlobalTheory.ShapeNeg
theorem _root_.solution {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Module.Dual F V) ∧ Nat.card (Module.Dual F V) = Nat.card V := by
  haveI : Module.Finite F V := Module.Finite.of_finite
  haveI : Finite (Module.Dual F V) := DFunLike.finite (Module.Dual F V)
  refine ⟨inferInstance, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := F), Module.natCard_eq_pow_finrank (K := F) (V := V),
    Subspace.dual_finrank_eq]
end GlobalTheory.ShapeNeg
