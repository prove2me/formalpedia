-- Prove2me | solution 2 for GlobalTheory.AdelicDetSpan.comp_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:20:14.061958+00:00
-- url     : https://prove2.me/submissions/c1a8e3bf-7999-4372-a1f7-297cbbab8494

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdelicDetSpan
variable {E : Type} [Field E] [NumberField E]
theorem solution (P : HeightOneSpectrum (𝓞 E)) (a : E) :
    comp P (algebraMap E (FiniteAdeleRing (𝓞 E) E) a) = algebraMap E (P.adicCompletion E) a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
