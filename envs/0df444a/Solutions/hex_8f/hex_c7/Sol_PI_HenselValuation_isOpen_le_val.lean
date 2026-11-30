-- Prove2me | solution 1 for PI.HenselValuation.isOpen_le_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:28:04.600508+00:00
-- url     : https://prove2.me/submissions/e117b802-db2e-49c1-8308-8723f8f2fb91

import Mathlib
import Definitions.hex_33.hex_63.Def_Formalism_PeriodIntegrals_Hensel
import Definitions.hex_e5.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselOpenValuation_IsOpenLeVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Polynomial Topology
open PI PI.HenselValuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace PI.HenselValuation
theorem _root_.solution {γ : ValueGroupWithZero F} (hγ : γ ≠ 0) :
    IsOpen {x : F | γ ≤ valuation F x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : γ ≤ valuation F x := hx
  have hx0 : valuation F x ≠ 0 := by
    intro h0
    rw [h0] at hx'
    exact hγ (le_antisymm hx' zero_le)
  rw [IsValuativeTopology.mem_nhds_iff']
  refine ⟨Units.mk0 _ hx0, fun y hy => ?_⟩
  have hy' : valuation F (y - x) < valuation F x := by simpa using hy
  show γ ≤ valuation F y
  rw [Valuation.map_eq_of_sub_lt _ hy']
  exact hx'
end PI.HenselValuation
