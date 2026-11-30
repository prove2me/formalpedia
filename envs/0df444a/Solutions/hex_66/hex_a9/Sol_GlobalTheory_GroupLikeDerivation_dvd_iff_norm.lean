-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.dvd_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:50.829846+00:00
-- url     : https://prove2.me/submissions/56093bb0-034c-48a5-bf0c-18944b947ff9

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    {q : ↥(intO C)} (hq : q ≠ 0) (x : ↥(intO C)) : q ∣ x ↔ ‖(q : C)⁻¹ * (x : C)‖ ≤ 1 := by
  have hq' : (q : C) ≠ 0 := fun h => hq (Subtype.ext h)
  constructor
  · rintro ⟨z, rfl⟩
    rw [Subring.coe_mul, inv_mul_cancel_left₀ hq']
    exact z.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul]
    exact (mul_inv_cancel_left₀ hq' _).symm
end GlobalTheory.GroupLikeDerivation
