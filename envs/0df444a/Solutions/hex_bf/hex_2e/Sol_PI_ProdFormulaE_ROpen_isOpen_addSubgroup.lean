-- Prove2me | solution 1 for PI.ProdFormulaE.ROpen.isOpen_addSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:49.828341+00:00
-- url     : https://prove2.me/submissions/737dba57-c257-46f6-bdfb-b364ea0cfdd7

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen
namespace PI.ProdFormulaE.ROpen
theorem _root_.solution {G : Type*} [TopologicalSpace G] [AddCommGroup G] [ContinuousAdd G]
    (H : AddSubgroup G) (U : Set G) (hU : IsOpen U) (h0 : (0 : G) ∈ U) (hUH : U ⊆ H) :
    IsOpen (H : Set G) := by
  exact H.isOpen_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds h0) hUH)
end PI.ProdFormulaE.ROpen
