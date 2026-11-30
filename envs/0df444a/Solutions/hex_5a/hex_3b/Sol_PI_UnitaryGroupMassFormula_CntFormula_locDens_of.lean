-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.locDens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:26:30.673858+00:00
-- url     : https://prove2.me/submissions/4cc5acbf-7708-4646-a9ef-f860cf00f7bb

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (h0 : ETwo) (hS : LocDensSplit) (hF : LocDensField) : LocDens := by
  intro F E _ _ _ _ _ _ _ M hl hc V _ _ H Λ hΛ ϖ hϖ ι _ _ G₀ h1 h2 h3 h4
  rcases h0 F E M.L with hE | hE
  · exact ⟨-1, Or.inr rfl, hF F E M hl hc hE V H Λ hΛ ϖ hϖ ι G₀ h1 h2 h3 h4⟩
  · exact ⟨1, Or.inl rfl, hS F E M hl hc hE V H Λ hΛ ϖ hϖ ι G₀ h1 h2 h3 h4⟩
end PI.UnitaryGroupMassFormula.CntFormula
