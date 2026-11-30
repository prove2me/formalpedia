-- Prove2me | solution 1 for PIW.MassDataColumns.idxCountStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:35:28.601659+00:00
-- url     : https://prove2.me/submissions/44de9141-9566-4505-aebf-89ceaedb87dd

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Theorems.hex_43.hex_cf.Thm_PIW_MassDataColumns_lIdxH_eq_of_red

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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (h1 : IdxProdH) (h2 : LocRedH) : IdxCountStep := by
  intro D X hb hK u hM hL
  rw [h1 X hb hK u hM hL]
  push_cast
  refine Finset.prod_congr rfl (fun p _ => ?_)
  obtain ⟨ρ, hs, hk, hc⟩ := h2 X hb hK u hM hL p
  exact lIdxH_eq_of_red X hb u p ρ hs hk hc
end PIW.MassDataColumns
