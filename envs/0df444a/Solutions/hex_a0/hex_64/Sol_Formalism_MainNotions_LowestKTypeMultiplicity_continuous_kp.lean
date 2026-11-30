-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.continuous_kp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:23:38.349766+00:00
-- url     : https://prove2.me/submissions/e385430e-9cb5-4531-8acc-8965a7b0faa7

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution : Continuous (fun κ : Formalism.REAL.KG ε => kp P κ) := by
  have h1 : Continuous (fun κ : Formalism.REAL.KG ε => Formalism.REAL.toMK κ) :=
    (Formalism.REAL.isClosedEmbeddingMatrix _ ε).1.continuous.comp continuous_subtype_val
  exact (continuous_const.matrix_mul h1).matrix_mul continuous_const
end Formalism.MainNotions.LowestKTypeMultiplicity
