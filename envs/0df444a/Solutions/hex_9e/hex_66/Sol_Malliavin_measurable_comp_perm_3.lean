-- Prove2me | solution 3 for Malliavin.measurable_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.420557+00:00
-- url     : https://prove2.me/submissions/ae7097dc-73a1-4c60-b138-bd674f6c454d

import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
import Definitions.hex_03.hex_58.Def_Malliavin_Simplex
set_option autoImplicit false
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
variable [MeasurableSpace T]
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Measurable fun t : Fin n → T => t ∘ σ := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
