-- Prove2me | solution 1 for PoleLengthBounds.ord_prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:33.764219+00:00
-- url     : https://prove2.me/submissions/d4302391-3d6b-4483-b41a-89107cc8c0e6

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_EqZeroOfOrdTop
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul
import Theorems.hex_37.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}
namespace PoleLengthBounds
theorem _root_.solution (ζ : Pts O A) [IsDVRAt ζ] (h : IsUnif A ϖ) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, ord ϖ ζ (f i) = 0) : ord ϖ ζ (∏ i ∈ s, f i) = 0 := by
  refine Finset.prod_induction f (fun x => ord ϖ ζ x = 0) (fun a b ha hb => ?_) (ord_one ζ h) hf
  rw [ord_mul ζ h, ha, hb, add_zero]
end PoleLengthBounds
