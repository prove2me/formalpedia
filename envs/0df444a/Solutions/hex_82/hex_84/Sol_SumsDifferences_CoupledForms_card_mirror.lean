-- Prove2me | solution 1 for SumsDifferences.CoupledForms.card_mirror
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:58.491279+00:00
-- url     : https://prove2.me/submissions/6426a528-cf54-4f21-974b-a87ed4e359f6

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_ac.hex_4c.Thm_SumsDifferences_CoupledForms_mirror_injective

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) : #(mirror Γ) = #Γ :=
  card_image_of_injective _ mirror_injective
end SumsDifferences.CoupledForms
