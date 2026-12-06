-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.PullSupp.propSupp_pullSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:11.298093+00:00
-- url     : https://prove2.me/submissions/281450e1-77a2-4b8d-b6b0-e5cb7075e05f

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperSupportPullbackSystem
import Theorems.hex_06.hex_08.Thm_GlobalTheory_CompanionTheory_GE_PullSupp_supportedIn_cokernel_pullSys
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CompanionTheory_GE_PullSupp_exists_proper_preimage
import Theorems.hex_5f.hex_e8.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_Allowed_mono
import Theorems.hex_82.hex_a4.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_mono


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PullSupp
namespace GlobalTheory.CompanionTheory.GE.PullSupp
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}}
    [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] (φ : Z ⟶ X), IsProper φ →
    φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ {E : X.Modules}, IsCoherent E →
    ∀ {S : ℕ → Subobject E}, ClosedSys I E S → PropSupp A (S 0) → PropSupp A (pullSys I φ E S 0) := by
  intro A _ _ I X Z _ _ _ φ hφ hc E _ S _ hS
  obtain ⟨T, hTp, hTs⟩ := hS
  obtain ⟨T', hT'p, hT's⟩ := exists_proper_preimage φ hφ hc T hTp
  exact ⟨T', hT'p, (supportedIn_cokernel_pullSys I φ E S T.support.isClosed hTs).mono hT's⟩
end GlobalTheory.CompanionTheory.GE.PullSupp
