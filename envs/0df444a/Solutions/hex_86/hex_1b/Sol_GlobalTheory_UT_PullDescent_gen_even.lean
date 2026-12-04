-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.gen_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:11.577756+00:00
-- url     : https://prove2.me/submissions/41b9a36f-80aa-4fea-9e8d-4c9c375d1f78

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Theorems.hex_7e.hex_30.Thm_GlobalTheory_UT_PullDescent_surj_base
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_76.Thm_GlobalTheory_EvenPull_eSec_inv
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_EvenPull_inv_left_comp
import Theorems.hex_7d.hex_bc.Thm_GlobalTheory_UT_PullDescent_prod_comm_val
import Theorems.hex_15.hex_a8.Thm_GlobalTheory_UU_inv_left_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
open TorusInvariance WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {K : Type} [Fintype K] {ε : K → ℤ}
variable (a : K → (G ⟶ G)) [∀ k, IsMonHom (a k)] (β : LB.Gen (LB.LinComb U.LG.L (fun k => (a k).left) ε))
  (hβ : β.IsGen) (nβ : ∀ y J, Good U.LG.L y J → val β (eSec G) y J = 1)
include hβ nβ
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution (hG : GlobalFnsSt) (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J) (hJ : Good U.LG.L z J) :
    val β (r ≫ (ι[G]).left) z J = val β r z J * ∏ k, val U.symG (r ≫ (a k).left) z J ^ ε k := by
  have := prod_comm_val U.LG.isLB β hβ U.symG U.symG_gen ![(ι[G]).left, 𝟙 G.left] (fun k => (a k).left)
    (fun i k => by
      fin_cases i
      · exact EvenPull.inv_left_comp (a k)
      · exact (Category.id_comp _).trans (Category.comp_id _).symm)
    G.hom (eSec G) (Over.w η[G]) (surj_base U hG).1 (fun i y J hJ => by
      fin_cases i
      · exact (congrArg (fun q => val β q y J) (EvenPull.eSec_inv G)).trans (nβ y J hJ)
      · exact (congrArg (fun q => val β q y J) (Category.comp_id _)).trans (nβ y J hJ))
    (fun k y J hJ => by
      have b := val_corr hJ U.symG_rig (𝟙 _)
      rw [val_pull hJ, val_one, Category.id_comp] at b
      have : eSec G ≫ (a k).left = eSec G := congrArg (fun q => q.left) (IsMonHom.one_hom (a k))
      rw [this, b]) Z r z J hJ
  rw [Fin.prod_univ_two] at this
  rw [← this]
  show _ = _ * (val β (r ≫ (ι[G]).left) z J ^ (1 : ℤ) * val β (r ≫ 𝟙 _) z J ^ (-1 : ℤ))
  rw [Category.comp_id, zpow_one, zpow_neg_one, mul_comm, inv_mul_cancel_right]
end GlobalTheory.UT.PullDescent
