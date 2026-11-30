-- Prove2me | solution 1 for OAI.SevenEighths.ResidueCharacter.inflate_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:11:51.442385+00:00
-- url     : https://prove2.me/submissions/772aac06-774b-4c08-a95d-84c8a2bf4a3d

import Definitions.hex_27.hex_69.Def_OAI_NumberTheory_DirichletL_ConductorPresentation
import Definitions.hex_23.hex_3a.Def_OAI_NumberTheory_DirichletL_ResidueCharacter
import Theorems.hex_0c.hex_c7.Thm_OAI_SevenEighths_ResidueCharacter_inflate_apply_unit

set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.ResidueCharacter
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open SevenEighths.ConductorPresentation
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A]
namespace OAI.SevenEighths.ResidueCharacter
theorem _root_.solution {M L K : Ideal A} (hML : M ≤ L) (hLK : L ≤ K)
    (χ : MulChar (A ⧸ K) ℂ) :
    inflate hML (inflate hLK χ) = inflate (hML.trans hLK) χ := by
  apply MulChar.ext
  intro u
  rw [inflate_apply_unit]
  let v : (A ⧸ L)ˣ := Units.map (Ideal.Quotient.factor hML).toMonoidHom u
  change inflate hLK χ (v : A ⧸ L) = _
  rw [inflate_apply_unit, inflate_apply_unit]
  exact congrArg χ (Ideal.Quotient.factor_comp_apply hML hLK (u : A ⧸ M))
end OAI.SevenEighths.ResidueCharacter
