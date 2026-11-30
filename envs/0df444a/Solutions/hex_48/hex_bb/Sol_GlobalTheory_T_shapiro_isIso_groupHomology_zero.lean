-- Prove2me | solution 1 for GlobalTheory.T.shapiro_isIso_groupHomology_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:55.075366+00:00
-- url     : https://prove2.me/submissions/8c0c2c54-bffe-40a7-95e2-2b4bc633ac06

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_cd.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ShapiroIsIsoGroupHomologyZero
import Theorems.hex_18.hex_ed.Thm_P2M_GlobalTheory_HomStab_ShapiroZero_H0__smul_c3ce741ccbab
import Theorems.hex_93.hex_a8.Thm_GlobalTheory_HomStab_ShapiroZero_linkExactnessStability_hom_fact
import Theorems.hex_5a.hex_4e.Thm_GlobalTheory_HomStab_isIso_map_ptMap_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k G H X : Type) [CommRing k] [Group G] [Group H] [MulAction G X] (φ : H →* G) (x : X) (hx : ∀ h, φ h • x = x), φ.range = MulAction.stabilizer G x → (∀ y : X, ∃ g : G, g • x = y) → ∀ A : Rep k G, IsIso (groupHomology.map φ (ptMap φ x hx A) 0) := by
  first
  | exact @GlobalTheory.HomStab.isIso_map_ptMap_zero
  | exact @GlobalTheory.HomStab.ShapiroZero.linkExactnessStability_hom_fact
  | exact @GlobalTheory.HomStab.ShapiroZero.H0π_smul
end _root_.GlobalTheory.T
