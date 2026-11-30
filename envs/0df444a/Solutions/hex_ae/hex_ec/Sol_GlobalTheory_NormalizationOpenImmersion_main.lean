-- Prove2me | solution 1 for GlobalTheory.NormalizationOpenImmersion.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:25.57195+00:00
-- url     : https://prove2.me/submissions/bddf5d55-ab62-4632-b674-8ac1e74b970c

import Mathlib
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToNormalization
import Theorems.hex_dd.hex_61.Thm_GlobalTheory_NormalizationOpenImmersion_isOpenImmersion_toNormalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.NormalizationOpenImmersion
namespace GlobalTheory.NormalizationOpenImmersion
theorem _root_.solution : ∀ {V P X : AlgebraicGeometry.Scheme.{0}} (c : V ⟶ P) (p : P ⟶ X) [IsSeparated p]
    (j : V ⟶ X) [IsOpenImmersion j] [inst : QuasiCompact c] [inst_1 : QuasiSeparated c]
    (h : c ≫ p = j), IsOpenImmersion c.toNormalization :=
  fun c p _ j _ _ _ h => isOpenImmersion_toNormalization c p j h
end GlobalTheory.NormalizationOpenImmersion
