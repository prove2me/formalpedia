-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.aeval_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:48:02.794598+00:00
-- url     : https://prove2.me/submissions/36aa9536-0275-4f14-9c2e-f546432deda3

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution (T : Module.End ℂ (RadSp k r z z' π π')) (C : Module.End ℂ Wq) {c : Fin r → ℂ} {g : Mx k r}
    (hT : ∀ (Ψ : RadSp k r z z' π π') (v : Wq),
      ((T Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v = (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (C v))
    (p : Polynomial ℂ) : ∀ (Ψ : RadSp k r z z' π π') (v : Wq),
      ((Polynomial.aeval T p Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v =
        (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (Polynomial.aeval C p v) := by
  have hpow : ∀ (m : ℕ) (Ψ : RadSp k r z z' π π') (v : Wq),
      (((T ^ m) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v =
        (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g ((C ^ m) v) := by
    intro m
    induction m with
    | zero => intro Ψ v; simp
    | succ m ih =>
      intro Ψ v
      rw [pow_succ, Module.End.mul_apply, ih, hT, pow_succ', Module.End.mul_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro Ψ v
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, ContinuousLinearMap.add_apply,
      hp, hq, map_add, LinearMap.add_apply, map_add]
  | monomial m a =>
    intro Ψ v
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      ContinuousLinearMap.smul_apply, hpow, map_smul]
end Formalism.FourierDecayAlt.P5.Kfp
