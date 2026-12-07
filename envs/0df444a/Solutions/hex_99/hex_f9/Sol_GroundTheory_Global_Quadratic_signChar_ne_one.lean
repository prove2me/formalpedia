-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.signChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:08.041793+00:00
-- url     : https://prove2.me/submissions/e32355ec-92c1-4848-aafc-0c5ff1a1dc95

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_e0.hex_92.Thm_GroundTheory_Global_Quadratic_exists_ne_one_of_card_eq_two
import Theorems.hex_2c.hex_e5.Thm_GroundTheory_Global_Quadratic_signChar_apply_of_ne_one
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable {G : Type*} [Group G] [Finite G]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hG : Nat.card G = 2) : signChar hG ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_ne_one_of_card_eq_two hG
  intro h
  have h1 := signChar_apply_of_ne_one hG hσ
  rw [h, MonoidHom.one_apply] at h1
  have h2 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1
  norm_num at h2
end GroundTheory.Global.Quadratic
