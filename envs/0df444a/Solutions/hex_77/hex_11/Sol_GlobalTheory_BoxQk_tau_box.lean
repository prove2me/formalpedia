-- Prove2me | solution 1 for GlobalTheory.BoxQk.tau_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:36.651154+00:00
-- url     : https://prove2.me/submissions/a08fcd90-2ef4-447d-9864-7d751ae2c32d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_43.hex_95.Thm_GlobalTheory_BoxFamily_psi_val
import Theorems.hex_c1.hex_ad.Thm_GlobalTheory_BoxFamily_rig_val
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι}
  {J' : ((TF (R := R) F).left ⟶ D'.P.A.left) → D'.P.L.ι}
variable (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'
namespace GlobalTheory.BoxQk
theorem _root_.solution (a b : D'.X) :
    omL pD y J J' (cP D' _ b) (cP D' _ a) * val (D'.tau a b) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J' =
      ∏ i, val (D.tau (pD.xe a i) (pD.xe b i)) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J := by
  have a₁ : ∀ χ, (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) ≫ D'.xK χ = (cP D' (TF (R := R) F) χ).left := fun χ =>
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have a₂ : (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) ≫ (toUnit (TK R)).left ≫ eSec D'.P.A =
      (1 : TF (R := R) F ⟶ D'.P.A).left :=
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have b₁ : ∀ χ, (omP pD y J J' (cP D' _ χ))⁻¹ * val (D'.psi χ) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J' = _ :=
    fun χ => (congrArg (fun q => (om pD.w y J J' q)⁻¹ *
    val (D'.psi χ) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J') (a₁ χ)).symm.trans
    (psi_val pD hJ hJ' χ (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F))
  have b₂ : omP pD y J J' 1 * val D'.rigK (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J' = _ :=
    (congrArg (fun q => om pD.w y J J' q *
    val D'.rigK (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J') a₂).symm.trans
    (rig_val pD hJ hJ' (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F))
  have b₃ := (b₁ (a + b)).trans (Finset.prod_congr rfl fun i _ => congrArg
    (fun χ => val (D.psi χ) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J)
    (show pD.xe (a + b) i = pD.xe a i + pD.xe b i by rw [map_add]; rfl))
  have e : ∀ (E : DegPre R) (I), Good E.P.L y I → ∀ a b : E.X,
      val (E.tau a b) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y I =
      val (E.psi (a + b)) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y I *
        (val (E.psi a) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y I)⁻¹ *
        (val (E.psi b) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y I)⁻¹ *
        (val E.rigK (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y I)⁻¹ := fun E I hI a b =>
    (val_mul hI _ _ _).trans (congrArg₂ (· * ·) ((val_mul hI _ _ _).trans (congrArg₂ (· * ·) ((val_mul hI _ _ _).trans
      (congrArg₂ (· * ·) rfl (val_inv _ _))) (val_inv _ _))) (val_inv _ _))
  refine (congrArg₂ (· * ·) rfl (e D' J' hJ' a b)).trans (Eq.trans ?_
    (Finset.prod_congr rfl fun i _ => e D J hJ (pD.xe a i) (pD.xe b i)).symm)
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← b₃, ← b₁ a, ← b₁ b, ← b₂, omL, ← cPoint_add, add_comm b a]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.BoxQk
