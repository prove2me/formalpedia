-- Prove2me | solution 3 for Spinor.coe_cliffordInvertibleVectorNormUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:23.997908+00:00
-- url     : https://prove2.me/submissions/9dbb1765-84ab-4ae3-a442-4a266cafc7d0

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
theorem solution (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) :
    (cliffordInvertibleVectorNormUnit Q m : R) = -Q m.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
