-- Prove2me | solution 1 for GlobalTheory.SelfUnif.sec_ext_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:58:35.886503+00:00
-- url     : https://prove2.me/submissions/015954b0-029c-4dba-9a57-37561710206a

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_sec_eq_zero_and_hom_eq_of_thickenings
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {X X' : Scheme.{0}} {L : LB X}
namespace GlobalTheory.SelfUnif
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    (H : Over (Spec (CommRingCat.of R))) [GrpObj H] [Smooth H.hom] [GeometricallyConnected H.hom] (hL : L.IsLB)
    {K : Type} [Fintype K] {φ : K → (H.left ⟶ X)} {ε : K → ℤ} (s s' : LB.Sec (LB.LinComb L φ ε))
    (h : ∀ n y J, Good L y J → sval s (fstG I n H).left y J = sval s' (fstG I n H).left y J) : s = s' := by
  refine DVR.SecOps.sec_ext fun j => ?_
  have := (sec_eq_zero_and_hom_eq_of_thickenings R I hI H).1 _ (DVR.linComb_isLB L hL φ ε)
    (DVR.SecOps.secAdd s (DVR.SecOps.secNeg s')) (fun n j => fn_ext fun y hy => by
      choose J hJ using fun ψ : ((Over.map (thick R I n)).obj (thickObj R I n H)).left ⟶ X => exists_chart hL (ψ y)
      refine (gs_pull (𝟙 _) _ y _ hy _).trans (Eq.trans ?_ (DVR.gs_zero (𝟙 _) y _ hy).symm)
      rw [Category.id_comp]
      have a := sec_trans s _ y hy (Good.mem hJ φ _)
      have b := sec_trans s' _ y hy (Good.mem hJ φ _)
      have c := a.trans ((congrArg _ (h n y J hJ)).trans b.symm)
      have c' := (gs_eq _ y _ hy _).symm.trans (c.trans (gs_eq _ y _ hy _))
      refine (gs_eq _ y _ hy _).trans ((congrArg _ ((map_add _ _ _).trans (congrArg _ (map_neg _ _)))).trans
        (((map_add _ _ _).trans (congrArg _ (map_neg _ _))).trans (add_neg_eq_zero.2 c')))) j
  exact add_neg_eq_zero.1 this
end GlobalTheory.SelfUnif
