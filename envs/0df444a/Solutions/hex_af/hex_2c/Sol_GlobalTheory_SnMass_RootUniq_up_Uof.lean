-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.up_Uof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:55.939998+00:00
-- url     : https://prove2.me/submissions/f156dbaa-fe19-4767-b1dd-585c00948118

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_a2.hex_a8.Thm_Formalism_QuantumDeterminants_Uof_diag
import Theorems.hex_dc.hex_24.Thm_Formalism_QuantumDeterminants_Uof_lower_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) {m : Mat k r} (hm : m ∈ Nset k r) : Up (Uof k r z m) :=
  ⟨Uof_lower_zero hm, Uof_diag hm⟩
end GlobalTheory.SnMass.RootUniq
