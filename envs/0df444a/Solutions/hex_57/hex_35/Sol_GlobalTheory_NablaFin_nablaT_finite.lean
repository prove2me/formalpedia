-- Prove2me | solution 1 for GlobalTheory.NablaFin.nablaT_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:16.079912+00:00
-- url     : https://prove2.me/submissions/32217a2d-8480-418e-9f71-b39d382c778d

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfColW
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_NablaFin_dualWeyl_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.NablaFin
theorem solution : ∀ (O : Type) [CommRing O] [IsNoetherianRing O] (N : ℕ) (ι : Type) [Fintype ι]
    (lam : ι → ℕ → ℕ), Module.Finite O (NablaT O N lam) := by
  intro O _ _ N ι _ lam
  haveI : ∀ τ, Module.Finite O (Formalism.GradedWeylDivisibility.dualWeyl O N N (res N (lam τ))) := fun τ => dualWeyl_finite O N _
  exact PiTensorProduct.finite
