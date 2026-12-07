-- Prove2me | solution 2 for DedekindZeta.Theta.norm_unitSMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:07.658113+00:00
-- url     : https://prove2.me/submissions/2bcc38fd-e525-43a9-803e-21f50f9230f8

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
set_option autoImplicit true
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Real nonZeroDivisors Classical FourierTransform RealInnerProductSpace ContDiff
open DedekindZeta DedekindZeta.Theta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
theorem solution (u : (𝓞 K)ˣ) (x : mixedEmbedding.mixedSpace K) :
    mixedEmbedding.norm (u • x) = mixedEmbedding.norm x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
