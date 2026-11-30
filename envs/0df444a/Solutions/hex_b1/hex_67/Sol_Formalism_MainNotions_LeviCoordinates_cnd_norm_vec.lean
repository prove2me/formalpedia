-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_norm_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:04.602052+00:00
-- url     : https://prove2.me/submissions/01c69af7-f19a-4c5c-8183-708d3cb9fa8b

import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_ee.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndHsLeDist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ‖cnd_vec M‖ = Real.sqrt (Formalism.REAL.hs M) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  unfold Formalism.REAL.hs
  rw [Fintype.sum_prod_type]
  rfl
end Formalism.MainNotions.LeviCoordinates
