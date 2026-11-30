-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.InLieN.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:03.588743+00:00
-- url     : https://prove2.me/submissions/e3f96a71-65a7-41d0-a2dc-3e7e9c5934a0

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
namespace InLieN
theorem _root_.solution {X : Mx k r} (hX : InLieN k r X) (c : ℝ) : InLieN k r ((c : ℂ) • X) := by
  unfold InLieN InA InLieHpk at *
  obtain ⟨hXL, hXA1, hXA2⟩ := hX
  have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  refine ⟨?_, fun a i h => ?_, fun i j h1 h2 h3 => ?_⟩
  · rw [Matrix.conjTranspose_smul, hs, smul_mul_assoc, mul_smul_comm, ← smul_add, hXL, smul_zero]
  · rw [Matrix.smul_apply, hXA1 a i h, smul_zero]
  · rw [Matrix.smul_apply, hXA2 i j h1 h2 h3, smul_zero]
end InLieN
end Formalism.MainNotions.LowestKTypeMultiplicity
