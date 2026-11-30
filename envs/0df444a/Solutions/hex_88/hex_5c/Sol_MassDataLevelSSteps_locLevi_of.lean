-- Prove2me | solution 1 for MassDataLevelSSteps.locLevi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:52.369023+00:00
-- url     : https://prove2.me/submissions/4ebdd616-0e9b-4ce1-b338-bf7649c5555f

import Mathlib
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
import Definitions.hex_e8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LocLevi
import Theorems.hex_d6.hex_71.Thm_MassDataLevelSSteps_relIndex_eq_of_le_of_dec
import Theorems.hex_fb.hex_cd.Thm_MassDataLevelSSteps_relIndex_traces
import Theorems.hex_25.hex_16.Thm_MassDataLevelSSteps_Hsub_le_Ssub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
variable {D : D7}
namespace MassDataLevelSSteps
theorem _root_.solution (ha : LeviRat) (hbI : LeviIntH) (hc : UnipotentIntegralInLevel) : LocLevi := by
  intro D X hb hK hM hL w p
  have e1 : idxS X hb w p = (conjugateLevelLocalSubgroup X hb hK w p).relIndex
      (KvSubT X p ⊓ Ssub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w)) := by
    unfold idxS
    exact relIndex_traces _ (conjugateLevelLocalSubgroup X hb hK w p) (KvSubT X p)
  have e2 : idxHp X hb w p = (conjugateLevelLocalSubgroup X hb hK w p).relIndex
      (KvSubT X p ⊓ Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X w)) := by
    unfold idxHp
    exact relIndex_traces _ (conjugateLevelLocalSubgroup X hb hK w p) (KvSubT X p)
  rw [e1, e2]
  apply relIndex_eq_of_le_of_dec
  · exact inf_le_inf_left _ (Hsub_le_Ssub _ _ _ _)
  · rintro a ⟨haK, haS⟩
    obtain ⟨n, h, hn, hh, rfl⟩ := ha X w p a haS
    have hhK := hbI X w p n h hn hh haK
    have hnK : n ∈ KvSubT X p := by
      have e : n = (n * h) * h⁻¹ := by group
      rw [e]
      exact (KvSubT X p).mul_mem haK ((KvSubT X p).inv_mem hhK)
    exact ⟨n, hc X hb hK hM hL w p n hn hnK, h, ⟨hhK, hh⟩, rfl⟩
end MassDataLevelSSteps
