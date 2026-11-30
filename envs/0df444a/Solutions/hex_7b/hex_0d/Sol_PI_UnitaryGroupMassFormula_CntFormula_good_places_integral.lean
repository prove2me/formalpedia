-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.good_places_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:46.515594+00:00
-- url     : https://prove2.me/submissions/62e47316-b345-4e53-a7ae-57d06c3989f4

import Mathlib
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
import Definitions.hex_25.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DdSNeZero
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
import Definitions.hex_ca.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepGood
import Theorems.hex_80.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_one_mem_ddS_zpow
import Theorems.hex_9c.hex_73.Thm_PI_UnitaryGroupMassFormula_CntFormula_flag_gram
import Theorems.hex_09.hex_ce.Thm_PI_CntNotIntW_frame_mem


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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : GoodEZ := by
  intro D T T' F0 Λ Z F' hF'
  obtain ⟨hT, -, -, hFr, hZ⟩ := hF'
  have hfr : fr D (F'.fl.e, F'.fl.z) = F'.fl.fvec := rfl
  refine ⟨fun b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [hfr]
    have h := PI.CntNotIntW.frame_mem Λ F' hFr.2 hT.1.1 b 1 (one_mem_ddS_zpow D _)
    rwa [one_smul] at h
  · rw [hfr, ← hZ]
    rfl
  · rw [hfr]
    exact flag_gram D F'.fl a b
end PI.UnitaryGroupMassFormula.CntFormula
