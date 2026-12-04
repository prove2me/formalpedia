-- Prove2me | solution 1 for GlobalTheory.TypeValues.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:49.766182+00:00
-- url     : https://prove2.me/submissions/f7f52e10-4cd6-4934-88d3-130879b437ef

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
open Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.TypeValues
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (a : 𝓞 E) :
    ∃ f : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) f = a * cO E a := by
  obtain ⟨f, hf⟩ := (hc.fixed ((a * cO E a : 𝓞 E) : E)).1 (by
    show star (algebraMap (𝓞 E) E (a * cO E a)) = algebraMap (𝓞 E) E (a * cO E a)
    rw [map_mul, algebraMap_cO, star_mul', star_star, mul_comm])
  have hi : IsIntegral ℤ f := by
    rw [← isIntegral_algebraMap_iff (B := E) (algebraMap F E).injective, hf]
    exact (a * cO E a).2
  exact ⟨⟨f, hi⟩, RingOfIntegers.ext hf⟩
end GlobalTheory.TypeValues
