-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_algP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:32.050068+00:00
-- url     : https://prove2.me/submissions/6244f0e9-9bef-4657-b5ce-3ff7aea55368

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (κ rd g C A N I S : ℝ) (j e n : ℕ) (hκ : 0 < κ) (hrd : 0 < rd) (hg : 0 < g) (hI : 0 < I)
    (h : 2 * j + 1 + 2 * e = n) :
    (rd ^ e * g) ^ 2 * (C * (((κ * rd / g) ^ n)⁻¹ * A) * (κ * rd / g) ^ (2 * j + 1) * S * (C * N / I) ^ (2 * j)) =
      C * (g ^ (n + 1) * ((κ ^ n)⁻¹ * A)) * (g ^ (2 * j))⁻¹ * κ * (C * κ * N / I) ^ (2 * j) * S := by
  subst h
  have e1 : C * κ * N / I = (C * N / I) * κ := by ring
  rw [e1, mul_pow (C * N / I)]
  generalize (C * N / I) ^ (2 * j) = X
  have hk0 : 0 < κ * rd / g := by positivity
  have e2 : ((κ * rd / g) ^ (2 * j + 1 + 2 * e))⁻¹ * (κ * rd / g) ^ (2 * j + 1) = ((κ * rd / g) ^ (2 * e))⁻¹ := by
    rw [pow_add]
    have := (pow_pos hk0 (2 * j + 1)).ne'
    field_simp
  have e3 : C * (((κ * rd / g) ^ (2 * j + 1 + 2 * e))⁻¹ * A) * (κ * rd / g) ^ (2 * j + 1) =
      C * A * ((κ * rd / g) ^ (2 * e))⁻¹ := by rw [← e2]; ring
  rw [e3]
  have e4 : κ ^ (2 * j + 1 + 2 * e) = κ ^ (2 * j) * κ * κ ^ (2 * e) := by rw [pow_add, pow_succ]
  have e5 : g ^ (2 * j + 1 + 2 * e + 1) = g ^ (2 * j) * g ^ (2 * e) * g ^ 2 := by ring
  have e6 : (rd ^ e * g) ^ 2 = rd ^ (2 * e) * g ^ 2 := by ring
  rw [e6, div_pow, mul_pow κ rd, e4, e5]
  have h1 := (pow_pos hrd (2 * e)).ne'
  have h2 := (pow_pos hκ (2 * e)).ne'
  have h3 := (pow_pos hκ (2 * j)).ne'
  have h4 := (pow_pos hg (2 * j)).ne'
  have h5 := (pow_pos hg (2 * e)).ne'
  field_simp
end Formalism.MainNotions.BridgeLemma
