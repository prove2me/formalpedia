-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.isClosed_generic_quadruples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:33:02.697249+00:00
-- url     : https://prove2.me/submissions/3937bf48-9b69-4c89-8208-816d17b3599b

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_e1.hex_77.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_N
import Theorems.hex_2f.hex_9e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_UW
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of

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
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) : IsClosed (S4 (k := k) (r := r) z z') := by
  have c11 : Continuous fun q : Q4 k r => (Matrix.of q.1.1 : Mx k r) := continuous_of.comp (continuous_fst.comp continuous_fst)
  have c12 : Continuous fun q : Q4 k r => (Matrix.of q.1.2 : Mx k r) := continuous_of.comp (continuous_snd.comp continuous_fst)
  have c21 : Continuous fun q : Q4 k r => (Matrix.of q.2.1 : Mx k r) := continuous_of.comp (continuous_fst.comp continuous_snd)
  have c22 : Continuous fun q : Q4 k r => (Matrix.of q.2.2 : Mx k r) := continuous_of.comp (continuous_snd.comp continuous_snd)
  have e : S4 (k := k) (r := r) z z' = (fun q : Q4 k r => (Matrix.of q.1.1 : Mx k r)) ⁻¹' UWset k r z ∩
      ((fun q : Q4 k r => (Matrix.of q.1.2 : Mx k r)) ⁻¹' Nset k r ∩
      ((fun q : Q4 k r => (Matrix.of q.2.1 : Mx k r)) ⁻¹' UWset k r z' ∩
      (fun q : Q4 k r => (Matrix.of q.2.2 : Mx k r)) ⁻¹' Nset k r)) := rfl
  rw [e]
  exact ((isClosed_UW z).preimage c11).inter (((isClosed_N k r).preimage c12).inter
    (((isClosed_UW z').preimage c21).inter ((isClosed_N k r).preimage c22)))
end Formalism.MainNotions.LowestKTypeMultiplicity
