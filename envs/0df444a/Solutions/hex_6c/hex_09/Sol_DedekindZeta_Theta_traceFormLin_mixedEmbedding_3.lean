-- Prove2me | solution 3 for DedekindZeta.Theta.traceFormLin_mixedEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:18.000328+00:00
-- url     : https://prove2.me/submissions/e45c4f43-36e1-46b3-bd26-85a9d26df84f

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
set_option autoImplicit true
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Real nonZeroDivisors Classical FourierTransform RealInnerProductSpace ContDiff
open DedekindZeta DedekindZeta.Theta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
theorem solution (η : mixedSpace K) (a : K) :
    traceFormLin K η (mixedEmbedding K a) = traceForm K η a := by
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
  | (try unfold traceFormLin; try unfold mixedEmbedding; try unfold traceForm; first | rfl | ring | abel | norm_num | simp_all | grind)
