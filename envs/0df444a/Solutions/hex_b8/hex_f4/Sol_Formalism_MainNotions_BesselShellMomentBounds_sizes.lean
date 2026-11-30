-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:37:58.903964+00:00
-- url     : https://prove2.me/submissions/6df47a3f-dc2c-49f5-9d8d-a93665476162

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_3e.hex_e4.Thm_Formalism_MainNotions_BesselShellMomentBounds_lam_lt_u

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (hCg : 1 ≤ Cg) (L : LocBessel D.R.k D.R.rS)
    (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b bv : ℝ) (hLoc : LocOk0 D Ch Cg L lam0 ka b ka)
    (hbv : Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv) (hSh : ShapeS L.u lam0 bv) :
    (2 : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ∧ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ≤ bv ∧ bv ≤ b ∧ 0 < ka ∧
      ka⁻¹ ≤ b ^ Ch ∧ 1 ≤ Tz D.R.k D.R.rS L.z := by
  obtain ⟨hk1, -, -, -, -, hStd, -, -⟩ := hLoc
  obtain ⟨-, hI, -, hka, -, hkinv, hT, -, -, -, hlam, -⟩ := hStd
  have hk0 : 0 < D.R.k := hk1
  have hkn : D.R.k ≤ 2 * D.R.rS + D.R.k + 1 := by omega
  have hnode := lam_lt_u hkn L.u lam0 hI hk0
  have hnc : ¬ IsCloud L.u lam0 ⟨D.R.k - 1, by omega⟩ := fun hc => by
    obtain ⟨i, hi⟩ := hc.2
    exact lt_asymm hi (hnode i)
  have h2 := ((hSh ⟨D.R.k - 1, by omega⟩).2 hnc).2
  have h3 := hlam ⟨D.R.k - 1, by omega⟩
  have h4 := neg_abs_le (lam0 ⟨D.R.k - 1, by omega⟩)
  have hbvb : bv ≤ b := by linarith
  have hn1 : (1:ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * D.R.rS + D.R.k + 1 by omega)
  have hn7 : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 := by
    calc ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) = ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 := pow_le_pow_right₀ hn1 (by norm_num)
  have hnbv : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ≤ bv := by
    have : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 :=
      le_mul_of_one_le_left (by positivity) hCg
    linarith
  rw [div_self hka.ne', one_pow, mul_one] at hT
  refine ⟨?_, hnbv, hbvb, hka, hkinv, hT⟩
  exact_mod_cast (show 2 ≤ 2 * D.R.rS + D.R.k + 1 by omega)
end Formalism.MainNotions.BesselShellMomentBounds
