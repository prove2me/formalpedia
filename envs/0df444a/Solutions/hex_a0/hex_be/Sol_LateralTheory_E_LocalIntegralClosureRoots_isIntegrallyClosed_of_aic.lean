-- Prove2me | solution 1 for LateralTheory.E.LocalIntegralClosureRoots.isIntegrallyClosed_of_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:10:36.955216+00:00
-- url     : https://prove2.me/submissions/1bd13a78-d2ff-4039-84d2-2a4471b1a827

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_33.hex_a0.Def_Development_EtaleCohomology_EtaleSheaves_LocalIntegralClosureRoots
import Theorems.hex_89.hex_93.Thm_LateralTheory_E_LocalIntegralClosureRoots_root_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LocalIntegralClosureRoots
namespace LateralTheory.E.LocalIntegralClosureRoots
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] (h : GlobalTheory.EtC.AIC A) :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x ⟨p, hp, hx⟩
  exact root_mem A (FractionRing A) h _ p rfl hp x (by rw [aeval_def]; exact hx)
end LateralTheory.E.LocalIntegralClosureRoots
