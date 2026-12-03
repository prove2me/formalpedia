-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.qdet_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:50.924222+00:00
-- url     : https://prove2.me/submissions/506620a5-6c5c-4ecf-8588-b263a755613b

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_d9.hex_e2.Thm_Formalism_FourierDecayAlt_P5_Kfp_EB_adj
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_35.hex_0a.Thm_Formalism_FourierDecayAlt_P_star_quantum_minor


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
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution (hπ : IsCRepOn (UWset k r z) π) (hc : ContinuousOn π (UWset k r z))
    (hu : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {m : ℕ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hB : IsFrameOf k r [z] Bs) (w : ℝ) : (qdet (EB π Bs) (w : ℂ)).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  have hgl := (frame_general_linear W k r m z π Bs ⟨hπ, hc⟩ hB).1
  have hst : ∀ a b, star (EB π Bs a b) =
      (((((fun _ => (1 : ℤˣ)) : Fin m → ℤˣ) a * ((fun _ => (1 : ℤˣ)) : Fin m → ℤˣ) b : ℤˣ) : ℤ) :
        Module.End ℂ W) * EB π Bs b a := by
    intro a b
    simp only [mul_one, Units.val_one, Int.cast_one, one_mul]
    rw [LinearMap.star_eq_adjoint]
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    exact EB_adj hπ hc hu hB b a x y
  have h := star_quantum_minor (Module.End ℂ W) m m (EB π Bs) (fun _ => 1) hgl hst id id (w : ℂ)
  simp only [Finset.prod_const_one, mul_one, Units.val_one, Int.cast_one, one_mul, Complex.star_def,
    Complex.conj_ofReal] at h
  exact h
end Formalism.FourierDecayAlt.P5.Kfp
