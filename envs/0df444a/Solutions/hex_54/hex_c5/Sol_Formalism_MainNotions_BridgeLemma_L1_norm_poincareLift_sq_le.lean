-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.norm_poincareLift_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:40.764711+00:00
-- url     : https://prove2.me/submissions/33388d07-7f90-434d-a4e0-2320cf1a15c0

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_c3.hex_65.Thm_Formalism_MainNotions_BridgeLemma_L1_hilbert_schmidt_sign_projection_le
import Theorems.hex_59.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_L1_hsR_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open Formalism.MainNotions.BridgeLemma.L1
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution (ε : Fin n → Bool) (s : Bool) : ‖P0 ε s‖ ≤ Real.sqrt n := by
  have h := hilbert_schmidt_sign_projection_le ε s
  rw [hsR_eq] at h
  exact Real.le_sqrt_of_sq_le h
end Formalism.MainNotions.BridgeLemma.L1
