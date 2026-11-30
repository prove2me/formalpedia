-- Prove2me | solution 1 for GlobalTheory.DeRham.LieExact.toLie_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:18.76717+00:00
-- url     : https://prove2.me/submissions/20f4a32a-bab5-4704-b626-df4318cc5920

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_2a.hex_61.Thm_GlobalTheory_DeRham_act_apply
import Theorems.hex_82.hex_f6.Thm_GlobalTheory_DeRham_LieExact_toLie_push
import Theorems.hex_8c.hex_45.Thm_GlobalTheory_Serre_Lie_map_act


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
theorem _root_.solution (H : LieExact A) (a : OAct O A) (x : O) (h : HdR A) :
    H.toLie a (act (dp0 R) (𝟙 _) a x h) = x • H.toLie a h := by
  haveI := a.hom x
  rw [act_apply (dp0 R) (𝟙 _) a x, H.toLie_push H a a (a.act x) h, Serre.Lie.map_act]
end LieExact
end GlobalTheory.DeRham
