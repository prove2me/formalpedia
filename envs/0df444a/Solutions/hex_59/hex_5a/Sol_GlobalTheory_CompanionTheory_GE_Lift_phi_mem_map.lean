-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.phi_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:04:41.189679+00:00
-- url     : https://prove2.me/submissions/642c1d04-7729-44ff-b5a6-277963b073c9

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
import Theorems.hex_d6.hex_e7.Thm_GlobalTheory_CompanionTheory_GE_Lift_coeff_phi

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
theorem _root_.solution (d : ℕ) (p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d p ∈ (I ^ d).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by
  rw [mem_map_C_iff]
  intro s
  rw [coeff_phi]
  exact (mem_reesAlgebra_iff I _).1 (coeff s p).2 d
end GlobalTheory.CompanionTheory.GE.Lift
