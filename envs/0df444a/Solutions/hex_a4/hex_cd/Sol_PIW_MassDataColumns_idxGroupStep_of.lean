-- Prove2me | solution 1 for PIW.MassDataColumns.idxGroupStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:35:34.106135+00:00
-- url     : https://prove2.me/submissions/42efd238-59dd-42f6-9442-acc658163e9a

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup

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
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace PIW.MassDataColumns
theorem _root_.solution (hKf : KfBridgeStep) : IdxGroupStep := by
  intro D X hb hK u _hM hL

  have hEq : unitaryLevelClosureSubgroup X hb u = unitaryLevelIntersection X hb hK u := by
    unfold unitaryLevelClosureSubgroup
    exact Subgroup.closure_eq (unitaryLevelIntersection X hb hK u)

  have hfin : ∀ y ∈ X.B.I.Kset,
      finHA X hb y ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    fun y hy => by
      unfold finHA
      exact hKf X.B.I hb y hy
  have hx : X.xu u ∈ X.B.I.Kset := X.xu_K u
  refine ⟨by rw [hEq]; rfl, ?_⟩
  rw [hEq]
  intro z hz
  obtain ⟨k, hk, e⟩ := (mem_conjugate_level_iff X hb u _).1 hz
  rw [KHg, Subgroup.mem_subgroupOf, ← e]
  have h1 := hfin _ hx
  have h2 := hfin k (hL.2.1 k hk)
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) (Subgroup.inv_mem _ h1)
end PIW.MassDataColumns
