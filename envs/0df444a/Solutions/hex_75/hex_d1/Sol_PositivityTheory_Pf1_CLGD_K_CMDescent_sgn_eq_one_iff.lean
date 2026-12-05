-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.sgn_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:30:29.507879+00:00
-- url     : https://prove2.me/submissions/e8887845-b2a2-477e-a0d6-0074b76614b5

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
theorem solution (g : E ≃ₐ[maximalRealSubfield E] E) : sgn E g = 1 ↔ g = 1 := by
  classical
  simp only [sgn, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    intro h'
    have := congrArg Units.val h'
    norm_num at this
