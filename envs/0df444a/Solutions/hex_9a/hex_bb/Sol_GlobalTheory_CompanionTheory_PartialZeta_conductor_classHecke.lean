-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PartialZeta.conductor_classHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:57.811232+00:00
-- url     : https://prove2.me/submissions/a1968157-eded-45fa-89c3-2662445eeb67

import Mathlib
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_81.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHeckeCharacterOfClassGroup
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_CompanionTheory_PartialZeta_standardOpenSubgroup_le_ker
import Theorems.hex_62.hex_f6.Thm_GlobalTheory_CompanionTheory_PartialZeta_idealLevel_top
import Theorems.hex_e2.hex_6b.Thm_GroundTheory_Global_IdeleGroup_map_idealLevel_le_ker_iff
import Theorems.hex_f6.hex_63.Thm_GroundTheory_Global_IdeleGroup_ord_eq_zero_of_mem_unitsLevel
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite



set_option autoImplicit false
open NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PartialZeta
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PartialZeta
theorem _root_.solution (ψ : AddChar (Additive (ClassGroup (𝓞 F))) ℂ) :
    (classHecke ψ).conductor = ⊤ := by
  have hne : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  have hle : Subgroup.map ofFinite (idealLevel (⊤ : Ideal (𝓞 F))) ≤ (classHecke ψ).toIdele.ker := by
    rintro _ ⟨z, hz, rfl⟩
    apply standardOpenSubgroup_le_ker ψ
    rw [mem_standardOpenSubgroup_iff_ord]
    intro v
    rw [idealLevel_top] at hz
    apply ord_eq_zero_of_mem_unitsLevel (n := 0)
    rw [← finiteComponent_toFinite, toFinite_ofFinite]
    exact Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hz v)
  have hd := ((classHecke ψ).map_idealLevel_le_ker_iff hne).mp hle
  exact top_le_iff.mp (Ideal.le_of_dvd hd)
end GlobalTheory.CompanionTheory.PartialZeta
