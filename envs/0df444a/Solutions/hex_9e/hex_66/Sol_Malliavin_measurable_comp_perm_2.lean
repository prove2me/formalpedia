-- Prove2me | solution 2 for Malliavin.measurable_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:37.341425+00:00
-- url     : https://prove2.me/submissions/aa306249-4170-426b-a31b-5cb9ff241392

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
