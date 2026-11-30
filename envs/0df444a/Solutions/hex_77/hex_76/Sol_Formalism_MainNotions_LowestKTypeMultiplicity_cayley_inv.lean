-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.cayley_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:04:14.429547+00:00
-- url     : https://prove2.me/submissions/10ecf419-9b20-41a9-bbed-3c6d3f6204a7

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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (hP : IsCayleyU k r ε P) : P⁻¹ * P = 1 ∧ P * P⁻¹ = 1 := by
  obtain ⟨-, hU⟩ := hP
  have h1 : star P * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : P * star P = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hinv : P⁻¹ = star P := Matrix.inv_eq_left_inv h1
  rw [hinv]
  exact ⟨h1, h2⟩
end Formalism.MainNotions.LowestKTypeMultiplicity
