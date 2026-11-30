-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.mem_bot_of_FrobQ_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:47:30.698344+00:00
-- url     : https://prove2.me/submissions/bf62bac4-7dfd-40de-aa22-633c74452856

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_60.hex_82.Thm_Formalism_L2_LocGap_Gal_Kur_eq
import Theorems.hex_65.hex_de.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kur_eq
import Theorems.hex_3b.hex_62.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_of_frobK_fixed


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
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) (h : FrobQ l x = x) : x ∈ Q0 l := by
  rw [← Kur_eq] at hx
  exact LocalClassField.mem_of_frobK_fixed finiteDimensional_Q0_alt hx h
end Formalism.L2.LocGap.Gal
