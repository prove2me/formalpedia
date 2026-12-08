-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.zsmul_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:52.357159+00:00
-- url     : https://prove2.me/submissions/79b436a1-1567-4184-a488-1c56948851ac

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Submodule.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MvPolynomial

variable {O : Type} [CommRing O] [IsDomain O]

theorem solution {σ : Type} (M : Submodule O (MvPolynomial σ (FractionRing O)))
    {x : MvPolynomial σ (FractionRing O)} (hx : x ∈ M) (z : ℤ) :
    z • x ∈ M := by
  exact M.toAddSubgroup.zsmul_mem hx z
