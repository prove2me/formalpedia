-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.phi_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:11:12.414723+00:00
-- url     : https://prove2.me/submissions/4879542b-c79e-4fcf-86f9-e95ea3fb8b16

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}
namespace GlobalTheory.CompanionTheory.GE.Lift
theorem _root_.solution (d : ℕ) (p q : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d (p - q) = phi I N d p - phi I N d q := by
  unfold GlobalTheory.CompanionTheory.GE.Lift.phi
  rw [map_sub, Polynomial.coeff_sub]
end GlobalTheory.CompanionTheory.GE.Lift
