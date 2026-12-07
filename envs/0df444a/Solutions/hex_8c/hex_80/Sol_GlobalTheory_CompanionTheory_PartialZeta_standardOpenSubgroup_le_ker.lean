-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PartialZeta.standardOpenSubgroup_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:46.335309+00:00
-- url     : https://prove2.me/submissions/278cb75c-7281-4b97-a445-ba9127b8ee4a

import Mathlib
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_81.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHeckeCharacterOfClassGroup
import Theorems.hex_9e.hex_4b.Thm_GlobalTheory_CompanionTheory_PartialZeta_classHecke_toIdele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PartialZeta
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PartialZeta
theorem _root_.solution (ψ : AddChar (Additive (ClassGroup (𝓞 F))) ℂ) :
    standardOpenSubgroup F ≤ (classHecke ψ).toIdele.ker := by
  intro x hx
  have h1 : IdeleGroup.toFractionalIdeal x = 1 := by
    rw [← MonoidHom.mem_ker, IdeleGroup.ker_toFractionalIdeal]
    exact hx
  rw [MonoidHom.mem_ker, classHecke_toIdele, IdeleGroup.toClassGroup_apply, h1, map_one, map_one]
end GlobalTheory.CompanionTheory.PartialZeta
