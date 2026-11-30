-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.smallR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:12:47.165418+00:00
-- url     : https://prove2.me/submissions/2d99df3c-7373-49c0-bd2c-5fcdcefcbf1f

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_85.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_L1_hs_le_cols
import Theorems.hex_59.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_L1_hsR_eq
import Theorems.hex_6f.hex_15.Thm_Formalism_MainNotions_BridgeLemma_L1_normR_lt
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
theorem _root_.solution {ε : Fin n → Bool} {s : Bool} {k : Matrix (Fin n) (Fin n) ℂ} (hk : inUJ ε k)
    {u v : Matrix (Fin n) (SgIx ε s) ℂ} (hu : hsR (u - P0 ε s) < 1 / 16) (hv : hsR (v - P0 ε s) < 1 / 16)
    (h : k * u = v) : hs k ≤ n + 2 * (5 / 2 * Real.sqrt n + 1 / 2) ^ 2 := by
  have e : k * P0 ε s = v + k * (P0 ε s - u) := by rw [Matrix.mul_sub, h]; abel
  have h1 : ‖k * P0 ε s‖ ≤ ‖v‖ + ‖k‖ * ‖P0 ε s - u‖ := by
    calc ‖k * P0 ε s‖ = ‖v + k * (P0 ε s - u)‖ := by rw [← e]
      _ ≤ ‖v‖ + ‖k * (P0 ε s - u)‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact Matrix.frobenius_norm_mul _ _
  rw [norm_sub_rev] at h1
  have h2 := normR_lt hu
  have h3 := normR_u hv
  have h4 := hs_le_cols s hk
  rw [hsR_eq, frobenius_eq_norm_sq] at h4
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h5 : ‖k‖ ≤ Real.sqrt n + 2 * ‖k * P0 ε s‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith [norm_nonneg (k * P0 ε s)]
  have h6 : ‖k * P0 ε s‖ ≤ 5 / 2 * Real.sqrt n + 1 / 2 := by
    nlinarith [norm_nonneg k, norm_nonneg (u - P0 ε s), norm_nonneg (k * P0 ε s)]
  rw [frobenius_eq_norm_sq]
  have h7 : ‖k * P0 ε s‖ ^ 2 ≤ (5 / 2 * Real.sqrt n + 1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  linarith
end Formalism.MainNotions.BridgeLemma.L1
