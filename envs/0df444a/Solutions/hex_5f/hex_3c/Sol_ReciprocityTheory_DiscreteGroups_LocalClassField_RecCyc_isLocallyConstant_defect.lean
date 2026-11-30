-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.isLocallyConstant_defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:47.27317+00:00
-- url     : https://prove2.me/submissions/a54199a8-ddee-47f1-87bb-fb00aee58f1d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_3d.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicA
import Theorems.hex_53.hex_94.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Deg2_IsTwoCocycle_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (M : TRep R G)
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
theorem _root_.solution {t : G → ℚ} (ht : IsLocallyConstant t) {m : (Fin 2 → G) → ℤ}
    (hm : ∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1)) : IsLocallyConstant m := by
  refine IsLocallyConstant.desc m (Int.cast : ℤ → ℚ) ?_ Int.cast_injective
  have : ((Int.cast : ℤ → ℚ) ∘ m) = fun g => t (g 0) + t (g 1) - t (g 0 * g 1) := funext hm
  rw [this]
  exact ((ht.comp_continuous (continuous_apply 0)).add (ht.comp_continuous (continuous_apply 1))).sub
    (ht.comp_continuous ((continuous_apply 0).mul (continuous_apply 1)))
end ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc
