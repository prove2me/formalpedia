-- Prove2me | solution 1 for GlobalTheory.BoxFamily.famMult_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:17.198883+00:00
-- url     : https://prove2.me/submissions/6b478bdb-ec0f-42f9-b07b-1ebf536617c2

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_BoxFamily_val_powGen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {Z : Scheme.{0}} {y : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J')
include hJ hJ'
omit hJ'
namespace GlobalTheory.BoxFamily
theorem _root_.solution (k : ℕ) (mu α : D.X) (r : Z ⟶ (TF (R := R) F).left) :
    val (DegPre.famMult D F k mu α) r y J = val (D.psi mu) (r ≫ jFK (R := R) F) y J ^ k *
      (val (D.psi (mu + α)) (r ≫ jFK (R := R) F) y J * (val (D.psi mu) (r ≫ jFK (R := R) F) y J)⁻¹ *
        (val (D.psi α) (r ≫ jFK (R := R) F) y J)⁻¹ * (val D.rigK (r ≫ jFK (R := R) F) y J)⁻¹) *
      val D.rigK (r ≫ jFK (R := R) F) y J ^ k :=
  (val_pull hJ _ _ _).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
    (congrArg₂ (· * ·) (val_powGen _ _ _ _ _ _ _) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) rfl (val_inv _ _))) (val_inv _ _))) (val_inv _ _))))) (val_powGen _ _ _ _ _ _ _)))
end GlobalTheory.BoxFamily
