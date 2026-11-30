-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.lieEquiv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:32:18.318275+00:00
-- url     : https://prove2.me/submissions/b5c0feaf-632c-4202-9970-9d11ed1fc4a5

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {R : Type} [CommRing R] {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
  {G H K : Over (Sp R)} [GrpObj G] [GrpObj H] [GrpObj K]
  [IsCommMonObj G] [IsCommMonObj H] [IsCommMonObj K]
open GlobalTheory.Serre.IsTensor
variable {G' H' : Over (Sp R)} [GrpObj G'] [GrpObj H'] [IsCommMonObj G'] [IsCommMonObj H']
  {a : OAct O G} {b : OAct O H} {a' : OAct O G'} {b' : OAct O H'}
  {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  (h : IsTensor H b G a M)
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution (r : R) (z : M ⊗[O] Lie a) :
    h.lieEquiv ((DistribSMul.toLinearMap O (Lie a) r).lTensor M z) = r • h.lieEquiv z := by
  induction z with
  | zero => simp
  | tmul m v => ext; simp
  | add z w hz hw => simp only [map_add, smul_add, hz, hw]
end GlobalTheory.Serre.IsTensor
