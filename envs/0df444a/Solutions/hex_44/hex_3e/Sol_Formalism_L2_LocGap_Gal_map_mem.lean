-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:05.69427+00:00
-- url     : https://prove2.me/submissions/57889c3f-1591-46b1-931a-fdf380dab3ba

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_86.hex_98.Thm_Formalism_L2_LocGap_Gal_eq_Kn
import Theorems.hex_be.hex_1b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_map_mem_Kn
import Theorems.hex_7f.hex_12.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_map_mem_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
variable {F : IntermediateField ℚ_[l] (Om l)}
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) (g : GQ l) {x : Om l}
    (hx : x ∈ F) : g x ∈ F := by
  rw [eq_Kn hF hle] at hx ⊢
  exact LocalClassField.map_mem_Kn l (Q0 l) _ (ofGQ g) hx
end Formalism.L2.LocGap.Gal
