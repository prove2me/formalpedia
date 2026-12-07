-- Prove2me | solution 2 for Malliavin.mem_symmetricSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:32.226482+00:00
-- url     : https://prove2.me/submissions/e7e67cb2-34fa-44cb-be27-ec7245c79572

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Recall
import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
set_option autoImplicit false
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
theorem solution {n : ℕ} {f : (Fin n → T) → E} :
    f ∈ symmetricSubmodule T E n ↔ IsSymmetric n f := by 
  exact Iff.rfl
