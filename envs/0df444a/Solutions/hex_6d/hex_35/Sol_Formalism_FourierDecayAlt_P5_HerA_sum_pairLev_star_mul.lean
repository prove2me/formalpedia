-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.sum_pairLev_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T14:22:11.027194+00:00
-- url     : https://prove2.me/submissions/fa27bb65-bec7-4189-b7db-67df1386cefa

import Definitions.hex_47.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormSplit
import Definitions.hex_7f.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSplitAssocMeasurePreserving
import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Theorems.hex_18.hex_3e.Thm_Formalism_FourierDecayAlt_P5_HerA_pairLev_sum_left
import Theorems.hex_c7.hex_9b.Thm_Formalism_FourierDecayAlt_P5_HerA_pairLev_sum_right
import Theorems.hex_01.hex_ec.Thm_Formalism_FourierDecayAlt_P5_HerA_act_mem_pres
import Theorems.hex_48.hex_3a.Thm_Formalism_FourierDecayAlt_P5_act_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
variable {μ : Measure (Mt k r)} {i : Fin (r + 1)} {U : Submodule ℂ (RadSp k r z z' π π')}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (hI : IntLevOn μ i U) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (M N : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) (hM : ∀ a b, M a b ∈ adjLev μ i U hI c hc)
    (hN : ∀ a b, N a b ∈ presAlg U) (x y : Ix S → RadSp k r z z' π π') (hx : ∀ a, x a ∈ U) (hy : ∀ a, y a ∈ U) :
    ∑ a, pairLev μ i (act (star M * N) x a) (y a) c = ∑ e, pairLev μ i (act N x e) (act M y e) c := by
  have hu : ∀ e, act N x e ∈ U := act_mem_pres N hN x hx
  rw [act_mul]
  have h1 : ∀ a, act (star M) (act N x) a = ∑ e, (M e a).2.unop (act N x e) := by
    intro a
    simp only [act, Matrix.star_apply]
    rfl
  simp only [h1]
  rw [Finset.sum_congr rfl fun a _ =>
    pairLev_sum_left hI hc Finset.univ _ (fun e => (hM e a).2.1 _ (hu e)) (hy a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ∀ a, pairLev μ i ((M e a).2.unop (act N x e)) (y a) c = pairLev μ i (act N x e) ((M e a).1 (y a)) c :=
    fun a => (star_mem (hM e a) : star (M e a) ∈ adjLev μ i U hI c hc).2.2 _ (hu e) _ (hy a)
  rw [Finset.sum_congr rfl fun a _ => hs a]
  rw [← pairLev_sum_right hI hc Finset.univ (hu e) _ fun a => (hM e a).1 _ (hy a)]
  rfl
end Formalism.FourierDecayAlt.P5.HerA
