-- Prove2me | solution 1 for GlobalTheory.PowTorusCoord.unit_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:08:12.942858+00:00
-- url     : https://prove2.me/submissions/2a97f7af-d87e-4c21-94c5-645a46df3c2b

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
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_PowTorusCoord_val_box
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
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
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
  {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of R)} {G G' : Over S} [GrpObj G] [GrpObj G']
  (p : (Over.map s).obj G ⟶ D.P.A) (p' : (Over.map s).obj G' ⟶ D'.P.A) (σ : Fin j → (G' ⟶ G))
  (hσ : ∀ i, IsMonHom (σ i)) (hp : ∀ i, p' ≫ pD.pw.pr i = (Over.map s).map (σ i) ≫ p) {χ : D'.X}
  {a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' χ) Oinvε)}
  {t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe χ i)) Oinvε)}
  (H : BoxMaps pD p p' (fun i => (Over.map s).map (σ i)) hp χ a t)
include hσ H
namespace GlobalTheory.PowTorusCoord
theorem _root_.solution (e₂ : (Over.map s).map η[G'] ≫ p' = 1)
    (hu : ∀ i, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (t i) (eSec G)) (LB.oneGen D.P.L)) :
    LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ a (eSec G')) (LB.oneGen D'.P.L) := by
  refine corr_of_val D'.P.isLB fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good' D.P.isLB y
  have e₃ := val_box pD p p' _ hp H ((Over.map s).map η[G']) (y := y) hJ hJ'
  rw [e₂, _root_.one_mul, inv_mul_cancel, _root_.one_mul, mul_inv_cancel, _root_.one_mul] at e₃
  have e₅ : val a (eSec G') y J' = 1 := e₃.trans (Finset.prod_eq_one fun i _ => by
    have := hσ i
    have e₁ : eSec G' ≫ (σ i).left = 𝟙 S ≫ eSec G :=
      (congrArg (fun q => q.left) (IsMonHom.one_hom (σ i))).trans (Category.id_comp _).symm
    exact (congrArg (fun r => val (t i) r y J) e₁).trans
      ((val_pull hJ _ _ _).symm.trans ((val_corr hJ (hu i) (𝟙 S)).trans (val_one _))))
  exact (val_pull hJ' _ _ _).trans ((congrArg (fun r => val a r y J') (Category.id_comp _)).trans
    (e₅.trans (val_one _).symm))
end GlobalTheory.PowTorusCoord
