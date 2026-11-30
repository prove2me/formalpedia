-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.densAtGood_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:49.864147+00:00
-- url     : https://prove2.me/submissions/d1470de0-8353-4488-a778-23b85e371b47

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Theorems.hex_3e.hex_dd.Thm_PI_UnitaryGroupMassFormula_CntFormula_densAtGood_at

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
theorem _root_.solution (h : LocDens) : DensAtGood :=
  fun D δ M hA L u u' _ _ _ _ ϖ hϖ Z p hG => densAtGood_at h D δ M hA L u u' ϖ hϖ Z p hG
end PI.UnitaryGroupMassFormula.CntFormula
