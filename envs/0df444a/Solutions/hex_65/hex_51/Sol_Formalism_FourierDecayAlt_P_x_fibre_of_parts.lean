-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.x_fibre_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:33.182726+00:00
-- url     : https://prove2.me/submissions/b15b5913-4874-4e73-b208-8efb28bd3c86

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_d5.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XFibreOfParts
import Theorems.hex_fe.hex_96.Thm_Formalism_FourierDecayAlt_P_TLC_xf_rad
import Theorems.hex_59.hex_3c.Thm_Formalism_FourierDecayAlt_P_TLC_xf_bound
import Theorems.hex_3b.hex_8d.Thm_Formalism_FourierDecayAlt_P_TLC_xf_equiv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_72.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_frame
import Theorems.hex_2f.hex_51.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.TL
namespace TLC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section fib
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end fib
end TLC
private theorem herm_Hpk_swap {k r : ℕ} (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) w v = star (herm (Hpk k r) v w) := by
  have hH : ∀ i j : Fin (2 * r + k + 1), star (Hpk k r i j) = Hpk k r j i := by
    intro i j
    simp only [Hpk, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp only [herm, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hH]
  ring
private theorem exists_isFrameOf_singleton_of_Tz_pos {k r : ℕ} {z' : Fin (2 * r + k + 1) → ℂ} (hk : 1 ≤ k) (hz' : inWb k r z')
    (hT' : 0 < Tz k r z') : ∃ B0 : Fin k → Fin (2 * r + k + 1) → ℂ, IsFrameOf k r [z'] B0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hbw : ∀ i : Fin (2 * r + (n + 1) + 1), r ≤ i.val → i.val ≤ r + (n + 1) → inWb (n + 1) r (bvec i) := by
    intro i h1 h2 j hj
    simp only [bvec, Pi.single_apply]
    split_ifs with h
    · subst h
      omega
    · rfl
  obtain ⟨a, ha, hind⟩ : ∃ a, inWb (n + 1) r a ∧ ∀ c : ℂ, a ≠ c • z' := by
    obtain ⟨i0, hi0⟩ : ∃ i : Fin (2 * r + (n + 1) + 1), i.val = r := ⟨⟨r, by omega⟩, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i : Fin (2 * r + (n + 1) + 1), i.val = r + 1 := ⟨⟨r + 1, by omega⟩, rfl⟩
    have hne : i0 ≠ i1 := fun h => by rw [h] at hi0; omega
    by_cases h : ∀ c : ℂ, bvec i0 ≠ c • z'
    · exact ⟨_, hbw i0 (by omega) (by omega), h⟩
    · simp only [ne_eq, not_forall, not_not] at h
      obtain ⟨c0, h0⟩ := h
      refine ⟨_, hbw i1 (by omega) (by omega), fun c hc => ?_⟩
      have e0 := congrFun h0 i0
      have e1 := congrFun hc i0
      have e2 := congrFun hc i1
      simp only [bvec, Pi.single_apply, Pi.smul_apply, smul_eq_mul, if_neg hne] at e0 e1 e2
      have hz0 : z' i0 ≠ 0 := fun h => by rw [h, mul_zero] at e0; exact one_ne_zero e0
      have hc0 : c = 0 := (mul_eq_zero.mp e1.symm).resolve_right hz0
      rw [hc0, zero_mul] at e2
      exact one_ne_zero e2
  obtain ⟨e, he, hez, hee, -⟩ := Q.LieAlgebraWeightVectors.exists_unit hz' hT' ha hind
  obtain ⟨Bs, hBs⟩ := Q.LieAlgebraWeightVectors.exists_frame he hz' hT'
  refine ⟨Fin.cons e (fun i => Bs (Fin.cast (by omega) i)), fun i => ?_, fun i j => ?_, fun i v hv => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using he
    · simpa using hBs.1 _
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hee
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [herm_Hpk_swap _ e, hBs.2.2 _ e (by simp), star_zero, if_neg (Fin.succ_ne_zero j).symm]
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hBs.2.2 _ e (by simp), if_neg (Fin.succ_ne_zero i)]
    · simp only [Fin.cons_succ]
      rw [hBs.2.1]
      simp [Fin.ext_iff]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hez
    · simpa using hBs.2.2 _ _ (by simp)
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.TL
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : TL.XFibOfParts := by
  intro hCell hOm hCapF hCapE Wp Wq _ _ _ _ _ _ P Bs X
  obtain ⟨B0, hB0⟩ := exists_isFrameOf_singleton_of_Tz_pos Bs.k_pos Bs.z'_mem Bs.T'_pos
  exact ⟨B0, hB0, fun Y => ⟨TLC.xf_bound hOm Bs hB0 _, TLC.xf_equiv hOm hCapE Bs hB0 _,
    fun Φ x hx => TLC.xf_rad hCell hOm hCapF Bs X hB0 Y Φ x hx⟩⟩
end Formalism.FourierDecayAlt.P
