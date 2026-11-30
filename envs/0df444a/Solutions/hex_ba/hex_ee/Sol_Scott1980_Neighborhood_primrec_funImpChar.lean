-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_funImpChar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:56.963826+00:00
-- url     : https://prove2.me/submissions/6f80522f-b934-4a32-aa5d-e1b84f03587f

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_b2.hex_c8.Thm_Scott1980_Neighborhood_primrec_consCharAt
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_ae.hex_ef.Thm_Domain_Recursive_primrec_isOne
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (fc0 fc1 : ℕ → ℕ) (hfc0p : Nat.Primrec fc0) (hfc1p : Nat.Primrec fc1) :
    Nat.Primrec (funImpChar P₀ P₁ fc0 fc1) :=
  primrec_selectFn (primrec_isOne.comp (primrec_consCharAt P₀ Nat.Primrec.left hfc0p))
    (primrec_isOne.comp (primrec_consCharAt P₁ Nat.Primrec.right hfc1p)) (Nat.Primrec.const 1)
end Scott1980.Neighborhood
