-- Prove2me | solution 1 for PIW.MassDataColumns.classCountStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:56:58.723252+00:00
-- url     : https://prove2.me/submissions/74ed8844-8d85-4074-be4d-c6557e170c38

import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Theorems.hex_cd.hex_27.Thm_PIW_MassDataColumns_massCl_of_triv
import Theorems.hex_91.hex_7b.Thm_PIW_MassDataColumns_isTopGroup_HA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open MeasureTheory
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
namespace PIW.MassDataColumns
theorem _root_.solution (hB : ClassBijStep) (hS : HAStabTrivStep) (hU : UnfoldGenStep) (hG : IdxGroupStep)
    (hO : OpenCompactStep) : ClassCountStep' := by
  intro D X hb hK u hGF hMT hL hStab hFin
  obtain ⟨hset, hle⟩ := hG X hb hK u hMT hL
  obtain ⟨hopen, hcpt⟩ := hO X hb hK u hMT hL
  have hcard := hB X hb hK u hGF hL
  have htriv := hS X hb hK u hGF hL hStab
  have hneC : Nonempty (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)) := by
    first
      | infer_instance
      | exact ⟨Quotient.mk _ 1⟩
      | exact ⟨DoubleCoset.mk _ _ 1⟩
  have hpos : 0 < Nat.card (ClsHA X hb u) := by
    rw [← hcard]
    exact Nat.card_pos
  haveI hfinH : Finite (ClsHA X hb u) := Nat.finite_of_card_ne_zero hpos.ne'
  haveI : IsTopologicalGroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := PIW.MassDataColumns.isTopGroup_HA _ _
  have hK2c : IsCompact (unitaryLevelClosureSubgroup X hb u : Set (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :=
    hcpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hopen) hle
  have hMF : MassFinite (GamHA X u) (unitaryLevelClosureSubgroup X hb u) := by
    refine ⟨hfinH, fun x => ?_⟩
    rw [htriv x]
    infer_instance
  obtain ⟨hcov, hne⟩ := hU X hb u hMT (unitaryLevelClosureSubgroup X hb u) hopen hK2c hMF
  have hm : massCl (GamHA X u) (unitaryLevelClosureSubgroup X hb u) = Nat.card (ClsHA X hb u) :=
    massCl_of_triv _ _ htriv
  rw [hcov, hm, hset, hcard]
  rw [hset] at hne
  field_simp
  exact (div_self hne).symm
end PIW.MassDataColumns
