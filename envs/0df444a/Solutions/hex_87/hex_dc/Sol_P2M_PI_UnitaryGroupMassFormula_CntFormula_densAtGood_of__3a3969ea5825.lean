-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of__3a3969ea5825
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:28.619222+00:00
-- url     : https://prove2.me/submissions/7137e25b-25df-49c3-9b4e-be35230fc43d

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Theorems.hex_5a.hex_3b.Thm_PI_UnitaryGroupMassFormula_CntFormula_locDens_of
import Theorems.hex_7c.hex_9c.Thm_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_of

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
theorem _root_.solution (h0 : ETwo) (hS : LocDensSplit) (hF : LocDensField) : DensAtGood :=
  densAtGood_of (locDens_of h0 hS hF)
end PI.UnitaryGroupMassFormula.CntFormula
