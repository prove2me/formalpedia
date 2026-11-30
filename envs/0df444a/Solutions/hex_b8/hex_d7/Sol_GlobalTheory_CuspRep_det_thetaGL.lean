-- Prove2me | solution 1 for GlobalTheory.CuspRep.det_thetaGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:32:25.949343+00:00
-- url     : https://prove2.me/submissions/31610c61-87e3-4a90-a468-19fc49435641

import Mathlib
import Definitions.hex_bb.hex_0b.Def_Development_AutomorphicArithmetic_IntegralCasts_Imports
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {R : Type} [CommRing R]
namespace GlobalTheory.CuspRep
theorem _root_.solution (c : R →+* R) (g : GL (Fin a) R) :
    GeneralLinearGroup.det (thetaGL a c g) = (Units.map c.toMonoidHom (GeneralLinearGroup.det g))⁻¹ := by
  change GeneralLinearGroup.det (PhiU a R * invT a R (GeneralLinearGroup.map c g) * (PhiU a R)⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, eq_inv_iff_mul_eq_one]
  apply Units.ext
  change ((GeneralLinearGroup.map c g)⁻¹).valᵀ.det * c g.val.det = 1
  rw [Matrix.det_transpose, RingHom.map_det]
  exact (Matrix.det_mul _ _).symm.trans (by
    rw [show c.mapMatrix g.val = (GeneralLinearGroup.map c g).val from rfl, Units.inv_mul, Matrix.det_one])
end GlobalTheory.CuspRep
