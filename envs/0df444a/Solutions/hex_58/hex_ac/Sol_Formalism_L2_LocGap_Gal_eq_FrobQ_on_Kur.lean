-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.eq_FrobQ_on_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:53:16.553137+00:00
-- url     : https://prove2.me/submissions/784130c4-2977-4e02-81c7-fd909daa2c67

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_60.hex_82.Thm_Formalism_L2_LocGap_Gal_Kur_eq
import Theorems.hex_04.hex_b2.Thm_Formalism_L2_LocGap_Gal_eq_FrobQ_of_congr
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_65.hex_de.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kur_eq
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn
import Theorems.hex_54.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Kur_iff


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
theorem _root_.solution (g : GQ l) (hg : ∀ x ∈ MaximalUnramifiedExtension l, ‖x‖ ≤ 1 → ‖g x - x ^ l‖ < 1) {x : Om l}
    (hx : x ∈ MaximalUnramifiedExtension l) : g x = FrobQ l x := by
  have hx' := hx
  rw [← Kur_eq] at hx'
  obtain ⟨n, hn, hxn⟩ := (LocalClassField.mem_Kur_iff finiteDimensional_Q0_alt x).1 hx'
  have hle : LocalClassField.Kn l (Q0 l) n ≤ MaximalUnramifiedExtension l := by
    rw [← Kur_eq]
    exact LocalClassField.Kn_le_Kur hn
  exact eq_FrobQ_of_congr (LocalClassField.finiteDimensional_Kn l (Q0 l) finiteDimensional_Q0_alt hn) hle g
    (fun y hy => hg y (hle hy)) hxn
end Formalism.L2.LocGap.Gal
