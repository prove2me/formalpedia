-- Prove2me | solution 1 for GlobalTheory.UU.TowerEx.exists_isCPMap_thickMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:42.081663+00:00
-- url     : https://prove2.me/submissions/b915fe82-331e-4ce8-89c3-20779f2404ad

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenPull
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_UU_TowerEx_isGrpPullback_thickMap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_UU_TowerEx_exists_cancel
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TowerEx
namespace GlobalTheory.UU.TowerEx
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {e : ℕ}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {P : CP G} {P₀ : CP (thickObj R I e G)}
    {P₁ : CP (thickObj R I (e + 1) G)} (h₀ : IsLevelCP I e P₀ P) (h₁ : IsLevelCP I (e + 1) P₁ P) :
    ∃ w, IsCPMap P₀ P₁ (thickTrans R I e) (thickMap R I e G) (thickMap_w I e G) w := by
  obtain ⟨_, h₀⟩ := h₀
  obtain ⟨_, h₁⟩ := h₁
  exact exists_cancel h₁ h₀ (isGrpPullback_thickMap I e G) (thickTrans_comp R I e)
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
end GlobalTheory.UU.TowerEx
