-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.weights_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:55.071538+00:00
-- url     : https://prove2.me/submissions/f6fb3db5-59b9-49f2-96d4-5686c81dd94b

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable (D : D7)
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (Pi0 Ph0 w Wp : ℝ) (A P : ℕ) (hPi1 : 1 ≤ Pi0) (hPh1 : 1 ≤ Ph0) (hw0 : 0 ≤ w)
    (hw : w ≤ Pi0 ^ 2) (hW0 : 0 ≤ Wp) (hWp : Wp ≤ (Ph0 * Pi0) ^ P) :
    w ^ 2 * Ph0 ^ A * Wp ≤ (Pi0 ^ (2 + P) * Ph0 ^ ((A + 1) / 2 + P)) ^ 2 := by
  have hPi0 : 0 ≤ Pi0 := le_trans zero_le_one hPi1
  have hPh0 : 0 ≤ Ph0 := le_trans zero_le_one hPh1
  have hA : A ≤ 2 * ((A + 1) / 2) := by omega
  have e1 : w ^ 2 ≤ Pi0 ^ 4 := by
    calc w ^ 2 = w * w := sq w
      _ ≤ Pi0 ^ 2 * Pi0 ^ 2 := mul_le_mul hw hw hw0 (sq_nonneg _)
      _ = Pi0 ^ 4 := by ring
  have e2 : Ph0 ^ A ≤ Ph0 ^ (2 * ((A + 1) / 2)) := pow_le_pow_right₀ hPh1 hA
  have e3 : Wp ≤ Pi0 ^ (2 * P) * Ph0 ^ (2 * P) := by
    calc Wp ≤ (Ph0 * Pi0) ^ P := hWp
      _ = Pi0 ^ P * Ph0 ^ P := by ring
      _ ≤ Pi0 ^ (2 * P) * Ph0 ^ (2 * P) :=
        mul_le_mul (pow_le_pow_right₀ hPi1 (by omega)) (pow_le_pow_right₀ hPh1 (by omega))
          (pow_nonneg hPh0 _) (pow_nonneg hPi0 _)
  calc w ^ 2 * Ph0 ^ A * Wp ≤ Pi0 ^ 4 * Ph0 ^ (2 * ((A + 1) / 2)) * (Pi0 ^ (2 * P) * Ph0 ^ (2 * P)) :=
        mul_le_mul (mul_le_mul e1 e2 (pow_nonneg hPh0 _) (pow_nonneg hPi0 _)) e3 hW0
          (mul_nonneg (pow_nonneg hPi0 _) (pow_nonneg hPh0 _))
    _ = (Pi0 ^ (2 + P) * Ph0 ^ ((A + 1) / 2 + P)) ^ 2 := by ring
end Formalism.MainNotions.TheoremBConstants
