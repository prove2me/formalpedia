-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.norm_Kur_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:43.532917+00:00
-- url     : https://prove2.me/submissions/b9666bd0-11e1-434f-80e9-2a3f9524daa2

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_47.hex_1e.Thm_Formalism_L2_LocGap_Gal_norm_Kur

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
theorem _root_.solution {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) (h0 : x ≠ 0) : ∃ k : ℤ, ‖x‖ = (l : ℝ) ^ k := by
  obtain ⟨a, ha⟩ := norm_Kur hx
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [norm_zero, norm_eq_zero] at ha
    exact h0 ha
  exact ⟨-a.valuation, ha.trans (Padic.norm_eq_zpow_neg_valuation ha0)⟩
end Formalism.L2.LocGap.Gal
