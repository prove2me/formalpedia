-- Prove2me | solution 3 for Malliavin.mem_sortedBy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:38.149121+00:00
-- url     : https://prove2.me/submissions/0202673e-244b-446f-867c-96035c076874

import Mathlib
import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
import Definitions.hex_03.hex_58.Def_Malliavin_Simplex
set_option autoImplicit false
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
variable [LinearOrder T]
theorem solution {n : ℕ} {σ : Equiv.Perm (Fin n)} {t : Fin n → T} :
    t ∈ sortedBy T n σ ↔ StrictMono (t ∘ σ) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold sortedBy; try unfold StrictMono; first | tauto | simp_all | grind | aesop)
