-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.isOpen_matStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:03:16.137883+00:00
-- url     : https://prove2.me/submissions/b5d107e7-1b71-4aed-ad64-10b5f89d8370

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution {M : Set (Fin n → A)} (hc : IsCompact M) (ho : IsOpen M) :
    IsOpen (matStab M) := by
  rw [isOpen_iff_eventually]
  intro m0 hm0
  have hcont : Continuous fun z : Matrix (Fin n) (Fin n) A × (Fin n → A) => z.1 *ᵥ z.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hc.eventually_forall_of_forall_eventually (P := fun m x => m *ᵥ x ∈ M)
    fun x hx => (hcont.tendsto (m0, x)).eventually (ho.mem_nhds (hm0 x hx))
end MassDataLevelSSteps.LatTop
