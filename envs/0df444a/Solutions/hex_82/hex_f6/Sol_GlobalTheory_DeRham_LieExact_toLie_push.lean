-- Prove2me | solution 1 for GlobalTheory.DeRham.LieExact.toLie_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:22.456809+00:00
-- url     : https://prove2.me/submissions/55392ec8-e42f-4b7d-a451-e8b42955c608

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (A B : Over (Sp R)) [GrpObj A] [GrpObj B]
variable {A B}
variable [IsCommMonObj A] [IsCommMonObj B] {O O' : Type} [CommRing O] [CommRing O']
namespace GlobalTheory.DeRham
namespace LieExact
theorem _root_.solution (H : LieExact A) (H' : LieExact B) (a : OAct O A) (b : OAct O' B)
    (g : A ⟶ B) [IsMonHom g] (h : HdR A) :
    H'.toLie b (push (dp0 R) (𝟙 _) g h) = Serre.Lie.map a b g (H.toLie a h) := by
  rw [H'.toLie_eq_iff, Serre.Lie.hom_map]
  exact ((H.toLie_eq_iff a).1 rfl).push g
end LieExact
end GlobalTheory.DeRham
