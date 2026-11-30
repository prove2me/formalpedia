-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:30.18667+00:00
-- url     : https://prove2.me/submissions/b71e1703-d45d-4705-994c-8c26b2ee412e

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
theorem _root_.solution (κ rd g C A N I : ℝ) (a e n : ℕ) (hκ : 0 < κ) (hrd : 0 < rd) (hg : 0 < g) (hI : 0 < I)
    (h : a + e = n) :
    C * (((κ * rd / g) ^ n)⁻¹ * A) * (C * (κ * rd / g) * N / I) ^ a * (rd ^ e * g) =
      C * (g ^ (n + 1) * ((κ ^ n)⁻¹ * A)) * (C * κ * N / (g * I)) ^ a := by
  subst h
  have e1 : C * (κ * rd / g) * N / I = (C * κ * N / (g * I)) * rd := by field_simp
  rw [e1, mul_pow]
  generalize (C * κ * N / (g * I)) ^ a = X
  have e2 : ((κ * rd / g) ^ (a + e))⁻¹ = g ^ (a + e) * (κ ^ (a + e))⁻¹ * (rd ^ a)⁻¹ * (rd ^ e)⁻¹ := by
    rw [div_pow, mul_pow, pow_add rd]
    field_simp
  rw [e2]
  have h1 : rd ^ a ≠ 0 := (pow_pos hrd a).ne'
  have h2 : rd ^ e ≠ 0 := (pow_pos hrd e).ne'
  field_simp
  ring
end Formalism.MainNotions.BridgeLemma
