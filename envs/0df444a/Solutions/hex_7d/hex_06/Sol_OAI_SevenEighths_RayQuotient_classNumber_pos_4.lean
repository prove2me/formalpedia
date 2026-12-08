-- Prove2me | solution 4 for OAI.SevenEighths.RayQuotient.classNumber_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:58:52.547396+00:00
-- url     : https://prove2.me/submissions/f861ef33-00a3-4645-9c4c-c0cfe793c25f

import Definitions.hex_96.hex_eb.Def_OAI_NumberTheory_DirichletL_RayOrthogonality
import Definitions.hex_47.hex_85.Def_OAI_NumberTheory_DirichletL_RayQuotient
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.RayQuotient
open SevenEighths.RayOrthogonality
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite (A ⧸ M)]
    (H : Subgroup (A ⧸ M)ˣ) (hH : globalUnits M ≤ H)
theorem solution : 0 < classNumber M H := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold classNumber; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
