-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.isCountablySpanning_boxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:43.224562+00:00
-- url     : https://prove2.me/submissions/9c2a1fac-a74a-41c0-82cf-de6599b291e3

import Mathlib
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_91.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmB
import Theorems.hex_a7.hex_de.Thm_PI_VolStabS_DeterminantAdmissible_boxes_seq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution : IsCountablySpanning (boxes F ι) := by
  obtain ⟨bs, h1, h2⟩ := boxes_seq (F := F) (ι := ι)
  exact ⟨bs, h1, h2⟩
end PI.VolStabS.DeterminantAdmissible
