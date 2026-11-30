-- Prove2me | solution 1 for Formalism.IndefR.NX.qpOf_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:02.992293+00:00
-- url     : https://prove2.me/submissions/c083bfc6-b1f6-4ad5-a369-1439718d67f3

import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)
namespace Formalism.IndefR.NX
theorem _root_.solution (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : Finset (PlE D.host)) :
    qpOf D Pq S ⊆ S := by
  classical
  intro P hP
  unfold qpOf at hP
  exact (Finset.mem_filter.1 hP).1
end Formalism.IndefR.NX
