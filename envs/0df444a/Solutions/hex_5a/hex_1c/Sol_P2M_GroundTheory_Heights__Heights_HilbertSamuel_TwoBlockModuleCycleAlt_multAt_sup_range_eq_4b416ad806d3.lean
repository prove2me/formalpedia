-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_multAt_sup_range_eq_4b416ad806d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:50:25.709153+00:00
-- url     : https://prove2.me/submissions/d30add96-f2e3-46fc-982b-2e02ad6d7fd4

import Mathlib
import Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Definitions.hex_3a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
import Theorems.hex_26.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_sup_range_le_e24b265318d8
import Theorems.hex_58.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mul_mem_sup_range_93f27f17fc4d
import Theorems.hex_f2.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_eq_of_mul_le_8d87d4368795


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
variable {K : Type} {ι : K → Type} {τ : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
theorem _root_.solution {P W : Ideal (MRing ι)} {s : MRing ι} {v : τ → MRing ι} (hW : W.IsPrime) {i : τ}
    (hi : v i ∉ W) : multAt (P ⊔ Ideal.span (Set.range fun j => s * v j)) W = multAt (P ⊔ Ideal.span {s}) W := by
  have := hW
  unfold multAt
  rw [dif_pos hW, dif_pos hW, GroundTheory.Heights₂.Heights.NumbersDVR.length_localizedQuot_eq_of_mul_le
    (sup_range_le P s v) hi (fun y hy => mul_mem_sup_range i hy)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
