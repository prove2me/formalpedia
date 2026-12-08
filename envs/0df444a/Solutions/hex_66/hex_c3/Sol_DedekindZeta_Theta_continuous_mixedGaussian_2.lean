-- Prove2me | solution 2 for DedekindZeta.Theta.continuous_mixedGaussian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.128396+00:00
-- url     : https://prove2.me/submissions/da79f004-a82d-4ef9-989d-15f7fc5929cc

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
set_option autoImplicit true
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Real nonZeroDivisors Classical FourierTransform RealInnerProductSpace ContDiff
open DedekindZeta DedekindZeta.Theta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
theorem solution : Continuous (mixedGaussian K) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mixedGaussian; first | fun_prop | continuity | measurability | simp_all | aesop)
