-- Prove2me | solution 1 for GlobalTheory.T.isNilpotent_ker_app_of_isPullback_of_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:40:19.455838+00:00
-- url     : https://prove2.me/submissions/e10450cb-6a1a-405f-9f0d-ec9b7f5c437b

import Mathlib
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerApp
import Mathlib
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerAppStatement
import Theorems.hex_ab.hex_04.Thm_GlobalTheory_NilThicken_isNilpotent_ker_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R₁ R₀ : CommRingCat.{0}) (g : R₁ ⟶ R₀) (Y₁ Y₀ : Scheme.{0}) (p₁ : Y₁ ⟶ Spec R₁) (p₀ : Y₀ ⟶ Spec R₀) (i : Y₀ ⟶ Y₁), IsPullback i p₀ p₁ (Spec.map g) → Function.Surjective g → IsNilpotent (RingHom.ker g.hom) → ∀ U : Y₁.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i.app U).hom) := by
  first | exact @GlobalTheory.NilThicken.isNilpotent_ker_app | exact GlobalTheory.NilThicken.isNilpotent_ker_app | (intros; apply GlobalTheory.NilThicken.isNilpotent_ker_app <;> assumption)
end _root_.GlobalTheory.T
