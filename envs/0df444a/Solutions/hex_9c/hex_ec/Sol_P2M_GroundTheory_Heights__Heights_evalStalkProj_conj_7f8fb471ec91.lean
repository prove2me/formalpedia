-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:19.315363+00:00
-- url     : https://prove2.me/submissions/c0503180-fd29-41c9-9b2b-09f654b13e74

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Theorems.hex_58.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_evalAtPrime_conj_777288b21ee6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (h : IsOver ρ w x) (y : (projectiveSpace A N).presheaf.stalk x) :
    evalStalkProj h.conj y = starRingEnd ℂ (evalStalkProj h y) :=
  evalAtPrime_conj h _
end GroundTheory.Heights₂.Heights
