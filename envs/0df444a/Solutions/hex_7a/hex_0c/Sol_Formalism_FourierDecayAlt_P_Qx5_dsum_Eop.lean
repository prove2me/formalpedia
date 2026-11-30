-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.dsum_Eop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:37:15.802068+00:00
-- url     : https://prove2.me/submissions/6ee354aa-b1c5-4153-8d0c-89e6faa4f16c

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_6c.hex_7f.Thm_Formalism_FourierDecayAlt_P_Qx5_Tm_Eop
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg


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
theorem _root_.solution (E : Fin n → Fin n → A) {t : ℕ} (a b : Fin t → Fin n) (θ : Fin t → ℂ) :
    dsum (Eop E) b a θ = ((-1 : ℂ) ^ t) • dsum E a b (fun k => -θ k) := by
  have h : ∀ σ τ : Equiv.Perm (Fin t), dP (Eop E) b a θ σ τ = ((-1 : ℂ) ^ t) • dP E a b (fun k => -θ k) τ σ := by
    intro σ τ
    unfold dP
    simp only [Tm_Eop]
    have : (List.ofFn fun k : Fin t => -Tm E (-θ k) (a (τ k)) (b (σ k))) =
        (List.ofFn fun k : Fin t => Tm E (-θ k) (a (τ k)) (b (σ k))).map Neg.neg := by
      rw [List.map_ofFn]; rfl
    rw [this, List.prod_map_neg, List.length_ofFn, Algebra.smul_def]
    simp
  unfold dsum
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [h, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, (Int.cast_commute _ _).eq]
end Formalism.FourierDecayAlt.P.Qx5
