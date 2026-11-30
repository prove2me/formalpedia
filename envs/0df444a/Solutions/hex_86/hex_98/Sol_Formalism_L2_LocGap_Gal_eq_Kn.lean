-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.eq_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:14.538802+00:00
-- url     : https://prove2.me/submissions/03632003-e08e-477e-ad49-69f641e2bf9e

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_47.hex_1e.Thm_Formalism_L2_LocGap_Gal_norm_Kur
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eq_Kn_of_norm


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
theorem _root_.solution (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) :
    F = LocalClassField.Kn l (Q0 l) (Module.finrank ℚ_[l] F) := by
  refine LocalClassField.eq_Kn_of_norm l (Q0 l) finiteDimensional_Q0_alt bot_le Module.finrank_pos ?_ ?_
  · rw [IntermediateField.finrank_bot, mul_one]
  · intro x hx
    obtain ⟨a, ha⟩ := norm_Kur (hle hx)
    exact ⟨algebraMap ℚ_[l] (Om l) a, IntermediateField.algebraMap_mem _ a,
      ha.trans (PadicAlgCl.norm_extends l a).symm⟩
end Formalism.L2.LocGap.Gal
