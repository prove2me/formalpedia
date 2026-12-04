-- Prove2me | solution 1 for GlobalTheory.T.cm_image_unique_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:21:04.00098+00:00
-- url     : https://prove2.me/submissions/c9eb692a-69f3-486f-803a-137d416d5046

import Mathlib
import Definitions.hex_cc.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmImageUniqueLattice
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_67.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmImageUniqueLatticeStatement
import Theorems.hex_8b.hex_79.Thm_GlobalTheory_CompanionTheory_Relay_cm_image_unique_lattice
import Theorems.hex_5d.hex_a9.Thm_PositivityTheory_Xgf_cm_image_unique_lattice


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Z : ∀ b : Bool, Curve0 H (sgnRt H b)) (P : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty P) (X : CMPack Z c FU i hP) (b : Bool) (a : PureType.lat hP (sgnRt H b)), (∃! u, X.IsImage b a u) ∧ ∀ u, X.IsImage b a u → IsTanAt Xo.univ.t.G _ u ∧ IsDerivAt0 (fun s => (FU.ex i P s).left) ((Z b).z • P a) (spMap (dualMap (algebraMap X.K ℂ)) ≫ u.left) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.cm_image_unique_lattice | exact GlobalTheory.CompanionTheory.Relay.cm_image_unique_lattice | (intros; apply GlobalTheory.CompanionTheory.Relay.cm_image_unique_lattice <;> assumption)
end _root_.GlobalTheory.T
