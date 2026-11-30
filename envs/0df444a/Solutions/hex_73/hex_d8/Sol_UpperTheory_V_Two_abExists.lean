-- Prove2me | solution 1 for UpperTheory.V.Two.abExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:56:24.637842+00:00
-- url     : https://prove2.me/submissions/7ba87c57-623e-42e3-b0d8-e4bfe39c1d37

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_06.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbExists
import Theorems.hex_8d.hex_37.Thm_UpperTheory_V_exists_numberField_isAbField_finrank_eq_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
namespace UpperTheory.V.Two
theorem _root_.solution :
    ∀ A : AbF, ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsAbField A L := by
  intro A
  obtain ⟨L, hF, hN, h, -⟩ := UpperTheory.V.exists_numberField_isAbField_finrank_eq_deg A
  exact ⟨L, hF, hN, h⟩
end UpperTheory.V.Two
