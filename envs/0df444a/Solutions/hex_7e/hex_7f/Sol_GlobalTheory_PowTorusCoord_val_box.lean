-- Prove2me | solution 1 for GlobalTheory.PowTorusCoord.val_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:56:20.078268+00:00
-- url     : https://prove2.me/submissions/ba57cc7f-e7c9-499e-b997-75037b752534

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPowGrpBaseChange
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsMonHomOfComm
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
import Theorems.hex_3d.hex_4a.Thm_GlobalTheory_PowLevelCompat_box_gen_val_along
import Theorems.hex_75.hex_e4.Thm_GlobalTheory_TorusCoordPull_prod_O
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
variable {T T' : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (p' : T' ⟶ D'.P.A) (ρ : Fin j → (T' ⟶ T))
  (hp : ∀ i, p' ≫ pD.pw.pr i = ρ i ≫ p)
namespace GlobalTheory.PowTorusCoord
theorem _root_.solution {x : D'.X} {a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' x) Oinvε)}
    {t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe x i)) Oinvε)} (H : BoxMaps pD p p' ρ hp x a t)
    {T₀ : Over (Spec (CommRingCat.of R))} (r : T₀ ⟶ T') {y : T₀.left} {J J'} (hJ : Good D.P.L y J)
    (hJ' : Good D'.P.L y J') :
    (omg pD y J J' ((r ≫ p') * cP D' T₀ x).left)⁻¹ * omg pD y J J' (cP D' T₀ x).left * omg pD y J J' (r ≫ p').left *
      (omg pD y J J' (1 : T₀ ⟶ D'.P.A).left)⁻¹ * val a r.left y J' = ∏ i, val (t i) (r.left ≫ (ρ i).left) y J := by
  refine Eq.trans ?_ (box_gen_val_along pD.w (Oφ_proj pD p p' ρ hp x) a t H r.left y hJ hJ')
  rw [← prod_O D' (r ≫ p') x (omg pD y J J')]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) rfl
  rw [← WeightPf.Oφ_comp]
  rfl
end GlobalTheory.PowTorusCoord
