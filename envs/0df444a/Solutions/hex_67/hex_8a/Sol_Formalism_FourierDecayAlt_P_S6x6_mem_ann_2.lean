-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S6x6.mem_ann
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:40:51.924666+00:00
-- url     : https://prove2.me/submissions/e299297f-a7d9-48ec-bb52-975b1b21f630

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_76.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalisationTypedIndependentExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S6x6
open NumberField NumberField.IsCMField Module Formalism.FourierDecayAlt.S6
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E}
theorem solution {L : Submodule ℤ E} (hL : IsFLattice E L) (t : E)
    (a : 𝓞 (maximalRealSubfield E)) :
    a ∈ ann hL t ↔ algebraMap (𝓞 (maximalRealSubfield E)) E a * t ∈ L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
