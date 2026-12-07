-- Prove2me | solution 2 for Malliavin.mem_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:02.184001+00:00
-- url     : https://prove2.me/submissions/9950628f-4d2e-4b15-b5c7-f2393ba6e366

import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
import Definitions.hex_03.hex_58.Def_Malliavin_Simplex
set_option autoImplicit false
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
theorem solution {n : ℕ} {t : Fin n → T} : t ∈ diagonal T n ↔ ¬ Function.Injective t := by 
  exact Iff.rfl
