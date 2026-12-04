-- Prove2me | solution 1 for GlobalTheory.KerWtStep.detShift_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:55.349482+00:00
-- url     : https://prove2.me/submissions/1814d339-c8ea-423a-b7a4-85c65ec1a17d

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetLL
import Definitions.hex_38.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueWeightConsecutiveStepsPartition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.KerJ NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.KerWtStep
open Formalism.MainNotions.GL3Columns
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {Pm : PeriodMap D.R C}
namespace GlobalTheory.KerWtStep
theorem _root_.solution {N : ℕ} (l : DomWeight N) (hN : 0 < N) : l.detShift = l.w ⟨N - 1, by omega⟩ := dif_pos hN
end GlobalTheory.KerWtStep
