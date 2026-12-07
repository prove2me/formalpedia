-- Prove2me | solution 2 for Formalism.L2.GenusGluing.Gen.asm_iota_OF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:24:29.108033+00:00
-- url     : https://prove2.me/submissions/6e43233e-561d-4cd5-b91a-fa252b3a932b

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (r : 𝓞 F) :
    iA F E (algebraMap (𝓞 F) E r) = iA F E (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
