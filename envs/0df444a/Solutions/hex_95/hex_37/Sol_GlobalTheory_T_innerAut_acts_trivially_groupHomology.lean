-- Prove2me | solution 1 for GlobalTheory.T.innerAut_acts_trivially_groupHomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:30:20.95037+00:00
-- url     : https://prove2.me/submissions/88bf26a8-593f-40ef-a231-ef04a5f2e5ef

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_3d.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsFreeResolutionShortExact
import Definitions.hex_35.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyLongExactMapsNaturalOfRes
import Definitions.hex_6a.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ProjectiveRepGroupHomologyPosVanishes
import Definitions.hex_8f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_InnerAutActsTriviallyGroupHomology
import Theorems.hex_5e.hex_2a.Thm_GlobalTheory_HomStab_conjActHom_hom_apply
import Theorems.hex_60.hex_19.Thm_GlobalTheory_HomStab_conj_map_eq_id_zero
import Theorems.hex_10.hex_95.Thm_GlobalTheory_HomStab_conj_map_eq_id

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
theorem _root_.solution : ∀ (k G : Type) [CommRing k] [Group G] (g : G) (n : ℕ) (A : Rep k G) (u : A ⟶ Rep.res (MulAut.conj g).toMonoidHom A), (∀ a, u.hom a = A.ρ g a) → groupHomology.map (MulAut.conj g).toMonoidHom u n = 𝟙 _ := by
  first
  | exact @GlobalTheory.HomStab.conj_map_eq_id
  | exact @GlobalTheory.HomStab.conj_map_eq_id_zero
  | exact @GlobalTheory.HomStab.conjActHom_hom_apply
end _root_.GlobalTheory.T
