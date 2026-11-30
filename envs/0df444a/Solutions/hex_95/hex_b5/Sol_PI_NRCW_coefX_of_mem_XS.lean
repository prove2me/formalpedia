-- Prove2me | solution 1 for PI.NRCW.coefX_of_mem_XS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:43.922169+00:00
-- url     : https://prove2.me/submissions/a4833eb6-ccff-4645-9cf3-468621c9ac88

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Theorems.hex_c7.hex_d8.Thm_PI_NRCW_coefX_add
import Theorems.hex_45.hex_dd.Thm_PI_NRCW_coefX_smul
import Theorems.hex_03.hex_3b.Thm_PI_NRCW_coefX_smul_e
import Theorems.hex_34.hex_e9.Thm_PI_NRCW_coefX_zero
import Theorems.hex_b7.hex_06.Thm_PI_NRCW_e_mem_X
import Theorems.hex_4a.hex_a9.Thm_PI_NRCW_fi_zero
import Theorems.hex_62.hex_d3.Thm_PI_NRCW_fi_add
import Theorems.hex_6c.hex_af.Thm_PI_NRCW_fi_smul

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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) {v : (VS D).V}
    (hv : v ∈ XS D F0) : v ∈ F0.X ∧ ∀ a, F0.coefX v a ∈ aaI D a := by
  unfold XS at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, x, hx, rfl⟩ := hy
    refine ⟨F0.X.smul_mem x (e_mem_X F0 a), fun b => ?_⟩
    rw [coefX_smul_e]
    split_ifs with h
    · subst h
      exact hx
    · exact fi_zero _
  | zero => exact ⟨F0.X.zero_mem, fun a => by rw [coefX_zero]; exact fi_zero _⟩
  | add y z _ _ hy hz =>
    refine ⟨F0.X.add_mem hy.1 hz.1, fun a => ?_⟩
    rw [coefX_add F0 hy.1 hz.1]
    exact fi_add _ (hy.2 a) (hz.2 a)
  | smul o y _ hy =>
    have e : o • y = (o : D.host.E) • y := (algebraMap_smul D.host.E o y).symm
    refine ⟨by rw [e]; exact F0.X.smul_mem _ hy.1, fun a => ?_⟩
    rw [e, coefX_smul F0 hy.1]
    exact fi_smul _ o (hy.2 a)
end PI.NRCW
