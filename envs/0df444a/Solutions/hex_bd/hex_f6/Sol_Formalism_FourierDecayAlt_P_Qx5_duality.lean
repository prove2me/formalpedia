-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:05:15.030047+00:00
-- url     : https://prove2.me/submissions/39cce96f-b062-45f2-9989-63f208c8c3d7

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_a1.hex_35.Thm_Formalism_FourierDecayAlt_P_Qx5_Eop_gl
import Theorems.hex_8e.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx5_dsum_qminor
import Theorems.hex_4d.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx5_dsum_perm
import Theorems.hex_7a.hex_0c.Thm_Formalism_FourierDecayAlt_P_Qx5_dsum_Eop
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution {E : Fin n → Fin n → A} (hE : GlRel E) {t : ℕ} (a b : Fin t → Fin n) (w : ℂ) :
    qminor E a b w = ((-1 : ℂ) ^ t) • qminor (Eop E) b a ((t : ℂ) - 1 - w) := by
  have h1 := dsum_qminor hE a b w
  have h2 := dsum_qminor (Eop_gl hE) b a ((t : ℂ) - 1 - w)
  rw [dsum_Eop] at h2
  have h3 : (fun k : Fin t => -((t : ℂ) - 1 - w - ((k : ℕ) : ℂ))) = (fun k : Fin t => w - ((k : ℕ) : ℂ)) ∘ Fin.revPerm := by
    funext k
    have hk : (k : ℕ) + 1 ≤ t := k.isLt
    simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub hk]
    push_cast
    ring
  rw [h3, dsum_perm, h1] at h2
  have hN : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h4 : (Fintype.card (Equiv.Perm (Fin t)) : ℂ) • (((-1 : ℂ) ^ t) • qminor E a b w) =
      (Fintype.card (Equiv.Perm (Fin t)) : ℂ) • qminor (Eop E) b a ((t : ℂ) - 1 - w) := by
    rw [← h2, smul_comm]
  have h5 := smul_right_injective A hN h4
  rw [← h5, smul_smul, ← mul_pow]
  simp
end Formalism.FourierDecayAlt.P.Qx5
