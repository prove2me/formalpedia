-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.homogIdeal_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:12.017793+00:00
-- url     : https://prove2.me/submissions/aad95dd6-54ad-4867-9c33-047fb7147783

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
theorem _root_.solution (J : Ideal R) :
    HomogIdeal (J.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) := by
  unfold GlobalTheory.CompanionTheory.GE.HomogIdeal
  intro d f hf
  rw [MvPolynomial.mem_map_C_iff] at hf ⊢
  intro m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs
  · exact hf m
  · exact zero_mem _
end GlobalTheory.CompanionTheory.GE.Lift
