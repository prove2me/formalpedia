-- Prove2me | solution 1 for GlobalTheory.T.besselSubgroup_product_measure_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:40:20.498232+00:00
-- url     : https://prove2.me/submissions/bb0badf1-0119-4a6e-832e-5d8431baf29b

import Mathlib
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_b8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaarStatement
import Theorems.hex_4b.hex_e3.Thm_GlobalTheory_muSof_isHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN → PI.IsMatGroup (Formalism.QuantumDeterminants.Sset k r z) ∧ Formalism.QuantumDeterminants.Sset k r z ⊆ GG k r ∧ PI.IsHaarOnM (Formalism.QuantumDeterminants.Sset k r z) (muSof μW μN) ∧ PI.IsRightInvM (Formalism.QuantumDeterminants.Sset k r z) (muSof μW μN) := by
  first | exact @GlobalTheory.muSof_isHaar | exact GlobalTheory.muSof_isHaar | (intros; apply GlobalTheory.muSof_isHaar <;> assumption)
end _root_.GlobalTheory.T
