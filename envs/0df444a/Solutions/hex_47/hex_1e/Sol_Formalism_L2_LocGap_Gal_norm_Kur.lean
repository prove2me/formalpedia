-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.norm_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:37:34.173068+00:00
-- url     : https://prove2.me/submissions/74ea871d-d15b-49a0-a2c3-5ac5af71865f

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_60.hex_82.Thm_Formalism_L2_LocGap_Gal_Kur_eq
import Theorems.hex_65.hex_de.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kur_eq
import Theorems.hex_54.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Kur_iff
import Theorems.hex_9c.hex_9c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_Kn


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
theorem _root_.solution {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) : ∃ a : ℚ_[l], ‖x‖ = ‖a‖ := by
  rw [← Kur_eq] at hx
  obtain ⟨n, hn, hxn⟩ := (LocalClassField.mem_Kur_iff finiteDimensional_Q0_alt x).1 hx
  obtain ⟨y, hy, h⟩ := LocalClassField.norm_Kn l (Q0 l) finiteDimensional_Q0_alt hn hxn
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
  exact ⟨a, h.trans (PadicAlgCl.norm_extends l a)⟩
end Formalism.L2.LocGap.Gal
