-- Prove2me | solution 1 for GlobalTheory.Published.PoincareDeRhamDuality.Test.exists_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:48:44.059165+00:00
-- url     : https://prove2.me/submissions/36d9e3e7-e139-4282-84ad-142d37d18ab0

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Theorems.hex_98.hex_44.Thm_GlobalTheory_AbDual_IsDual_isPerfect
import Theorems.hex_88.hex_0f.Thm_GlobalTheory_AbDual_cupSquare_of_free
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_AbDual_exists_isCorrForm
import Theorems.hex_4a.hex_78.Thm_GlobalTheory_AbDual_smooth_prod
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c2.hex_2f.Thm_GlobalTheory_TauTwist_IsScalarForm_zero_right
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoincareDeRhamDuality GlobalTheory.Published.PoincareDeRhamDuality.Test
variable (R : Type) [CommRing R]
namespace GlobalTheory.Published.PoincareDeRhamDuality.Test
theorem _root_.solution (D : DualAbelianScheme) (F : AbelianDeRham.Free) (A : Over (Sp R)) [GrpObj A] (g : ℕ)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    ∃ (B : Over (Sp R)) (_ : GrpObj B) (P : LB (A ⊗ B).left) (φ : HdR A →ₗ[R] HdR B →ₗ[R] R),
      IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧ IsDual A B P ∧ IsCorrForm (dp0 R) (𝟙 _) A B P φ := by
  obtain ⟨B, _, P, hB, hd, h₁, h₂⟩ := D _ A hA
  have hP := h₁.isPerfect h₂
  obtain ⟨φ, hφ⟩ := exists_isCorrForm
    (cupSquare_of_free F (AbelianSchemeGerms.isAbelianScheme_tensor A B hA hB) (smooth_prod hg (hd g hg)))
    hP.isLB hP.zero_left hP.zero_right
  exact ⟨B, _, P, φ, hB, hd g hg, h₁, hφ⟩
end GlobalTheory.Published.PoincareDeRhamDuality.Test
