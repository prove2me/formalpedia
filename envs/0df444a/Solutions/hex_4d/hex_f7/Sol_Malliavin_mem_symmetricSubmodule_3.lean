-- Prove2me | solution 3 for Malliavin.mem_symmetricSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:53.602139+00:00
-- url     : https://prove2.me/submissions/5ee05eb0-9a8c-46ab-8cbb-aca758d331ba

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold symmetricSubmodule; try unfold IsSymmetric; first | tauto | simp_all | grind | aesop)
