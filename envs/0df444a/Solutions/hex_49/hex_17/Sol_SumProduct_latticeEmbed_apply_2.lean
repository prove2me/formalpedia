-- Prove2me | solution 2 for SumProduct.latticeEmbed_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.715578+00:00
-- url     : https://prove2.me/submissions/d8986d6f-ab61-41b6-b040-88ad207659b5

import Mathlib
import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
theorem solution {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    latticeEmbed K α = NumberField.mixedEmbedding K (algebraMap (𝓞 K) K α) := by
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
  | (try unfold latticeEmbed; try unfold NumberField.mixedEmbedding; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
