-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.pullback_map_comp_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:55.100579+00:00
-- url     : https://prove2.me/submissions/00526dd6-af0c-4bc2-8e37-9f91886904c3

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution (φ : Z ⟶ X) {D E : X.Modules} {Q : Z.Modules} (f : D ⟶ E)
    (q : (Scheme.Modules.pullback φ).obj E ⟶ Q) :
    (Scheme.Modules.pullback φ).map f ≫ q = 0 ↔
      f ≫ (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E Q q = 0 := by
  rw [← Adjunction.homEquiv_naturality_left]
  constructor
  · intro h
    rw [h, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  · intro h
    apply ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv D Q).injective
    rw [h, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
end GlobalTheory.CompanionTheory.GE
