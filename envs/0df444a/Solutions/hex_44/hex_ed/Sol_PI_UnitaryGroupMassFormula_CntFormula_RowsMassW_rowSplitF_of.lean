-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowSplitF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:07.192139+00:00
-- url     : https://prove2.me/submissions/8b8bcf3f-fd53-4044-8889-0cafe10b8f72

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Theorems.hex_43.hex_21.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_isSplitF_of
import Theorems.hex_cb.hex_b7.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gz_dual
import Theorems.hex_9e.hex_2b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hermForm_shifted_vector_zero
import Theorems.hex_5d.hex_15.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gz_ok
import Theorems.hex_cb.hex_fe.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_giso_dual
import Theorems.hex_53.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_giso_z_eq_zero_of_hT_z_eq_zero
import Theorems.hex_0e.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_giso_ok
import Theorems.hex_3e.hex_a4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_giso_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (h1 : RowDualFrame) (h2 : RowZUnit) (h3 : TraceOne) : RowSplitF := by
  intro D u F0 Λ hΛ
  obtain ⟨g, hg, hok⟩ := h1 D u F0 Λ hΛ
  obtain ⟨l0, hl0, hlp, hl1⟩ := h2 D u F0 Λ hΛ
  obtain ⟨t, ht⟩ := h3 D
  have hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ := hΛ.2.1.2.1
  have hzΛ : F0.z ∈ Λ := hΛ.2.1.2.2.1.1
  have hg' := gz_dual hg hlp
  have hok' := gz_ok hok hu hzΛ hl0
  have hz' := hermForm_shifted_vector_zero (F0 := F0) (g := g) hl1
  have hd := giso_dual hg' (t : D.host.E)
  exact ⟨giso F0 (gz (F0 := F0) g l0) (t : D.host.E),
    isSplitF_of ⟨hd, giso_iso hg' ht⟩ (hT_giso_z_eq_zero_of_hT_z_eq_zero hz' _) (giso_ok hok' hu t) hu⟩
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
