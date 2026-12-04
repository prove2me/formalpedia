-- Prove2me | solution 1 for PI.CntNotIntW.exists_trOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:38.854284+00:00
-- url     : https://prove2.me/submissions/f6e4ba67-556c-40f6-96c5-00c504d7b5a5

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f0.hex_21.Thm_P2M_Formalism_BasicNotions_Examples__conj_bE_1b7792543d69
import Theorems.hex_95.hex_38.Thm_P2M_Formalism_BasicNotions_Examples__conj_half_fd73dbaccdef
import Theorems.hex_cd.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__isIntegral_halfB_ddb84c385864


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ∃ x : D.host.E, IsIntegral ℤ x ∧ x + D.host.conj x = 1 := by
  have hc := Formalism.BasicNotions.Examples₂.conj_bE (H := D.host)
  refine ⟨(1 + D.host.sqd) / 2, Formalism.BasicNotions.Examples₂.isIntegral_halfB (H := D.host), ?_⟩
  first
    | (rw [Formalism.BasicNotions.Examples₂.conj_half (H := D.host), hc]; ring)
    | (rw [map_div₀, map_add, map_one, hc, map_ofNat]; ring)
end PI.CntNotIntW
