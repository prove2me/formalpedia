-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_spherical_L1_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:13.665379+00:00
-- url     : https://prove2.me/submissions/190e18f1-6ae6-44d2-b79e-5b9c5480165c

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_f7.hex_7a.Thm_Formalism_MainNotions_BridgeLemma_spherical_L1_of_lowest_K_decay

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
open L1
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h2 : admF2 Fm) : FamilyIntegrabilityOfDecay Fm :=
  fun h x i => spherical_L1_of_lowest_K_decay _ (h2 x i) (h x i)
end Formalism.MainNotions.BridgeLemma
