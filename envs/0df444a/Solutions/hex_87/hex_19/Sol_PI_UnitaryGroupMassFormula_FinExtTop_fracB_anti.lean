-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.FinExtTop.fracB_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:48.067808+00:00
-- url     : https://prove2.me/submissions/ed103c00-fc3d-4060-98bd-545b5818002a

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Theorems.hex_7f.hex_37.Thm_PI_UnitaryGroupMassFormula_FinExtTop_mem_fracB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop Topology Filter
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
namespace PI.UnitaryGroupMassFormula.FinExtTop
theorem _root_.solution (ϖ : O') {i j : ℕ} (h : i ≤ j) : fracB ϖ j ≤ fracB ϖ i := by
  intro x hx
  rw [mem_fracB] at hx ⊢
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c * ϖ ^ (j - i), by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]⟩
end PI.UnitaryGroupMassFormula.FinExtTop
