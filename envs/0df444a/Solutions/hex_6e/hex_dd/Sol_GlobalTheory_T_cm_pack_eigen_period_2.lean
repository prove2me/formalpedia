-- Prove2me | solution 2 for GlobalTheory.T.cm_pack_eigen_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:37.514978+00:00
-- url     : https://prove2.me/submissions/a2332f10-d0ec-4b8f-ae8c-1423dff7d913

import Mathlib
import Definitions.hex_d6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackEigenPeriod
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_2a.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackEigenPeriodStatement
import Theorems.hex_c5.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Fl_CoordPart_isDerivAt0_of_isCMVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Z : ∀ b : Bool, Curve0 H (sgnRt H b)) (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (X : CMPack Z c FU i hP) (b : Bool) (τ : E →+* ℂ) (a : PureType.lat hP (sgnRt H b)) (v : epsAt (under X.y) ⟶ Xo.univ.t.G), X.IsCMVec b τ a v → IsDerivAt0 (fun s => (FU.ex i P s).left) ((Z b).z • tyPart ty τ (P a)) (spMap (dualMap (algebraMap X.K ℂ)) ≫ v.left) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.CoordPart.isDerivAt0_of_isCMVec | exact GlobalTheory.CompanionTheory.Ar.Fl.CoordPart.isDerivAt0_of_isCMVec | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.CoordPart.isDerivAt0_of_isCMVec <;> assumption)
end _root_.GlobalTheory.T
