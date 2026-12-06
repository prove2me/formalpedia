-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.pullback_map_smulHom_appTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:45.966828+00:00
-- url     : https://prove2.me/submissions/015427bf-fc8d-4555-aad5-b72bcc6420a4

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
import Theorems.hex_0d.hex_54.Thm_GlobalTheory_CompanionTheory_GE_pushforward_map_smulHom_appTop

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
theorem _root_.solution (φ : Z ⟶ X) (E : X.Modules) (a : Γ(X, ⊤)) :
    (Scheme.Modules.pullback φ).map (GroundTheory.Arith.SchemeCoh.smulHom E a) =
      GroundTheory.Arith.SchemeCoh.smulHom _ (φ.appTop a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_map_smulHom_appTop]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.naturality _).symm.trans
    (GroundTheory.Arith.SchemeCoh.smulHom_comp _ _)
end GlobalTheory.CompanionTheory.GE
