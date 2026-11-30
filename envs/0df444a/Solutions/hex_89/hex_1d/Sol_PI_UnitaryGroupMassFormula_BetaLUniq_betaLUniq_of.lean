-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:19.192295+00:00
-- url     : https://prove2.me/submissions/7e15df8a-0b16-421d-8b2f-e8b9c62c43e7

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Theorems.hex_92.hex_77.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_hS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (h1 : GramNondeg) (h2 : AgreeOnH) (h3 : WAniso) (h4 : LineReduce)
    (h5 : EigenvalueLastLineOne) : PI.BetaLUniq := by
  intro D u u' Λ F F' F'' β₁ β₂ hF hT' hT'' hG' hG'' hP1 hP2 hs1 hs2
  have hdim := finrank_hS D
  have n' := h1 (hS D) Λ F F' hF.1 hF.2.2.1 hT'.1 hT'.2.2
  have n'' := h1 (hS D) Λ F F'' hF.1 hF.2.2.1 hT''.1 hT''.2.2
  have hH := h2 (hS D) Λ F F' F'' β₁ β₂ D.R.k hF.1 hF.2.2.1 hT''.1 hdim n' n'' hs1 hs2
  exact h4 (hS D) Λ F F' F'' β₁ β₂ D.R.k hdim n' (h3 D u' F') hP1.1.1 hP2.1.1 hP1.2.1 hP2.2.1
    hP1.2.2.1 hP2.2.2.1 hH (h5 D u u' Λ F F' F'' β₁ β₂ hF hT' hT'' hG' hG'' hP1 hP2 hs1 hs2)
end PI.UnitaryGroupMassFormula.BetaLUniq
