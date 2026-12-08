-- Prove2me | solution 3 for DedekindZeta.Theta.norm_unitSMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:35.310617+00:00
-- url     : https://prove2.me/submissions/777e3320-21a9-474b-818f-bd41e49aa0b0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mixedEmbedding.norm; first | rfl | ring | abel | norm_num | simp_all | grind)
