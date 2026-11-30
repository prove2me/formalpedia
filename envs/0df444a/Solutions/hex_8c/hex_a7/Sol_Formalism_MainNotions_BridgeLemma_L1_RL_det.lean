-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.RL_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:27:40.002754+00:00
-- url     : https://prove2.me/submissions/505ce428-3232-4663-8db0-cb1d540b1326

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_f8.hex_b3.Thm_Formalism_MainNotions_BridgeLemma_L1_Lc_det
import Theorems.hex_5b.hex_fe.Thm_Formalism_REAL_normSq_det_indefinite_unitary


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
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution {Q : Type} [Fintype Q] [DecidableEq Q] {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : inUJ ε g) : LinearMap.det (RL (Q := Q) g) = 1 := by
  unfold RL
  have := LinearMap.det_conj ((Lc (Q := Q) g).restrictScalars ℝ) (Re_ n Q).symm
  rw [LinearEquiv.symm_symm] at this
  rw [this, LinearMap.det_restrictScalars, Lc_det, map_pow, Algebra.norm_complex_apply, normSq_det_indefinite_unitary hg, one_pow]
end Formalism.MainNotions.BridgeLemma.L1
