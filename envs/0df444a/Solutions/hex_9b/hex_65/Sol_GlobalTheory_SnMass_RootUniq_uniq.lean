-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:26.833077+00:00
-- url     : https://prove2.me/submissions/c3227712-a668-402c-beb0-ae2e4accedbe

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_SnMass_RootUniq_eq_of_map_eq
import Theorems.hex_f9.hex_7e.Thm_GlobalTheory_SnMass_RootUniq_continuous_rootCoords
import Theorems.hex_69.hex_79.Thm_GlobalTheory_SnMass_RootUniq_injOn_rootCoords
import Theorems.hex_77.hex_81.Thm_GlobalTheory_Amp_RootMove_measurableSet_notR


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
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {g : Mat k r}
    (hg : g ∈ GG k r) (hG : Gf k r z z' g ≠ 0) {p : Point ℂ (r + 1)} (hp : ZhatO k r z z' g = ptMat p)
    {μ ν : Measure (Mt k r)} (hμ : μ {x | Matrix.of x ∉ Rset k r g} = 0) (hν : ν {x | Matrix.of x ∉ Rset k r g} = 0)
    (h : μ.map (rootCoords k r z' p) = ν.map (rootCoords k r z' p)) : μ = ν :=
  eq_of_map_eq (S := {x : Mt k r | Matrix.of x ∈ Rset k r g}) (measurableSet_notR g).of_compl
    (continuous_rootCoords z' p) (injOn_rootCoords hz hz' hg hG hp) hμ hν h
end GlobalTheory.SnMass.RootUniq
