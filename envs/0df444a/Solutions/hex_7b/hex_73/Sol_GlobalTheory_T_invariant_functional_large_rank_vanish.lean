-- Prove2me | solution 1 for GlobalTheory.T.invariant_functional_large_rank_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:58:15.028653+00:00
-- url     : https://prove2.me/submissions/62e1f473-d23b-456f-90db-9633f842673c

import Mathlib
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanish
import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_3e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanishStatement
import Theorems.hex_89.hex_b9.Thm_GlobalTheory_DetEqv_vanish_of_vanish_off_rowZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), GlobalTheory.DetEqv.VanishAt k n → ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ), n + 1 < m →
    ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) → ∀ L : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin m) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k)),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin m) k),
          (Φ' : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X) =
            (Φ : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X * (g : Matrix (Fin m) (Fin m) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      (∀ Φ : GlobalTheory.SplitWeil.SB (Y × Matrix (Fin (n + 1)) (Fin m) k),
        (∀ (y : Y) (X : Matrix (Fin (n + 1)) (Fin m) k), X 0 = 0 → (Φ : Y × Matrix (Fin (n + 1)) (Fin m) k → ℂ) (y, X) = 0) →
        L Φ = 0) →
      L = 0 := by
  first | exact @GlobalTheory.DetEqv.vanish_of_vanish_off_rowZero | exact GlobalTheory.DetEqv.vanish_of_vanish_off_rowZero | (intros; apply GlobalTheory.DetEqv.vanish_of_vanish_off_rowZero <;> assumption)
end _root_.GlobalTheory.T
