-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.entryR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:11:42.809051+00:00
-- url     : https://prove2.me/submissions/4e3016a9-a64d-4f00-8422-cdbd7b729586

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_ec.hex_98.Thm_Formalism_MainNotions_BridgeLemma_L1_hsR_entry_le
import Theorems.hex_59.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_L1_hsR_eq
import Theorems.hex_1b.hex_6d.Thm_Formalism_MainNotions_BridgeLemma_L1_normR_u
import Theorems.hex_f7.hex_e6.Thm_Formalism_REAL_frobenius_eq_norm_sq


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
theorem _root_.solution {ε : Fin n → Bool} {s : Bool} {g : Matrix (Fin n) (Fin n) ℂ} {u : Matrix (Fin n) (SgIx ε s) ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hg : hs g ≤ R ^ 2) (hu : hsR (u - P0 ε s) < 1 / 16) (i : Fin n) (j : SgIx ε s) :
    ‖(g * u) i j‖ ≤ R * (Real.sqrt n + 1) := by
  have hg' : ‖g‖ ≤ R := by
    rw [frobenius_eq_norm_sq] at hg
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 hg
  have hu' := normR_u hu
  have he : ‖(g * u) i j‖ ≤ ‖g * u‖ := by
    have := hsR_entry_le (g * u) i j
    rw [hsR_eq] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  calc ‖(g * u) i j‖ ≤ ‖g * u‖ := he
    _ ≤ ‖g‖ * ‖u‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ R * (Real.sqrt n + 1 / 4) := by gcongr
    _ ≤ R * (Real.sqrt n + 1) := by gcongr; norm_num
end Formalism.MainNotions.BridgeLemma.L1
