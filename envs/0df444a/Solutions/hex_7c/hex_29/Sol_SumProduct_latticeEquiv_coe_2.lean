-- Prove2me | solution 2 for SumProduct.latticeEquiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:46.181839+00:00
-- url     : https://prove2.me/submissions/af2f0ea2-f54b-4d66-87ae-9a8dbb5b953e

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open NumberField.mixedEmbedding
theorem solution {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    ((latticeEquiv K α : mixedSpace K)) = latticeEmbed K α := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mixedSpace; try unfold latticeEmbed; first | rfl | simp_all | ring | omega | grind | aesop)
