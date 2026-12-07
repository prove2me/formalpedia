-- Prove2me | solution 2 for Malliavin.mem_sortedBy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:50.68626+00:00
-- url     : https://prove2.me/submissions/f38afd09-8e9f-46a8-8a2b-f11c4651a64a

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
  exact Iff.rfl
