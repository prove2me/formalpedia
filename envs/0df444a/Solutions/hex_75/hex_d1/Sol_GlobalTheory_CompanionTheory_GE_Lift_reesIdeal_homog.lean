-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.reesIdeal_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:41:29.294966+00:00
-- url     : https://prove2.me/submissions/c484ba27-c154-4e1e-a9a5-e892d48067be

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_homogeneousComponent
import Theorems.hex_cf.hex_5c.Thm_GlobalTheory_CompanionTheory_GE_Lift_mem_reesIdeal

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
theorem _root_.solution {L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R)}
    (hhom : ∀ e, HomogIdeal (L e))
    (hL : ∀ k e, (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k)) :
    HomogIdeal (reesIdeal L hL) := by
  unfold GlobalTheory.CompanionTheory.GE.HomogIdeal at hhom ⊢
  intro e p hp
  rw [GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal] at hp ⊢
  intro d
  rw [GlobalTheory.CompanionTheory.GE.Lift.phi_homogeneousComponent]
  exact hhom d e _ (hp d)
end GlobalTheory.CompanionTheory.GE.Lift
