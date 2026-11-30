-- Prove2me | solution 1 for GlobalTheory.SchurProjCompare.onMatrices_umat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:51.166135+00:00
-- url     : https://prove2.me/submissions/d3db2e81-3df0-4008-ad0b-7bde843d453b

import Mathlib
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_UnitarySchurProjector
import Definitions.hex_62.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SesqEqZeroOfDiagEqZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Theorems.hex_37.hex_8c.Thm_GlobalTheory_SchurProjCompare_toGroup_umat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData GlobalTheory.IndefiniteRowSideFullHecke.UnitarySchurOrthogonality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SchurProjCompare
open Matrix Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SchurProjCompare
theorem _root_.solution (π : UJ ε → (H →L[ℂ] H)) (g : UJ ε) : onMatrices π (umat g) = π g := by
  have h : umat g ∈ UJset ε := g.2
  rw [onMatrices, dif_pos h, toGroup_umat]
end GlobalTheory.SchurProjCompare
