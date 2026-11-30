-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaIndep.betaIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:06:18.440357+00:00
-- url     : https://prove2.me/submissions/0e2ee065-e78d-4853-b868-d086e86a292f

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_4d.hex_ce.Thm_PI_UnitaryGroupMassFormula_BetaIndep_s0_eq
import Theorems.hex_12.hex_76.Thm_PI_UnitaryGroupMassFormula_BetaIndep_isScalar_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (h : PI.ScalPairs.BetaL D u u') :
    PI.ScalPairs.BetaFree D u u' := by
  intro hg F0 Λ hR x y hx hy β₁ β₂ h1 h2
  have hΛ : Submodule.IsLattice D.host.E Λ := hR.1.1
  have H := h hg F0 Λ hR x y hx hy β₁ β₂ h1 h2
  exact ⟨s0_eq Λ _ _ _ β₁ β₂ hΛ H _, isScalar_iff Λ _ _ _ β₁ β₂ H⟩
end PI.UnitaryGroupMassFormula.BetaIndep
