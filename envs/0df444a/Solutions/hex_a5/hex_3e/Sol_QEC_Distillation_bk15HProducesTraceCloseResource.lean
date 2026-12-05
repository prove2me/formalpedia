-- Prove2me | solution 1 for QEC.Distillation.bk15HProducesTraceCloseResource
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:47:07.226743+00:00
-- url     : https://prove2.me/submissions/a926224a-baa4-48d8-86dd-a30006dbfe60

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm

import Theorems.hex_59.hex_a4.Thm_QEC_Distillation_BK15_Threshold_bk15AcceptedLayer_error_eq_iteration_succ
import Theorems.hex_7a.hex_55.Thm_QEC_Distillation_BK15_Threshold_bk15AcceptedRunHOutput_succ_eq_semanticSchedule
import Theorems.hex_9f.hex_52.Thm_QEC_Distillation_BK15_Threshold_bk15HInputError_lt_epsilonStar_of_FStar_lt
import Theorems.hex_31.hex_c9.Thm_QEC_Distillation_BK15_Threshold_bk15HInputError_nonneg
import Theorems.hex_c9.hex_25.Thm_QEC_Distillation_BK15_Threshold_bk15Iteration_antitone
import Theorems.hex_78.hex_96.Thm_QEC_Distillation_BK15_Threshold_bk15Iteration_eventually_lt
import Theorems.hex_9c.hex_e8.Thm_QEC_Distillation_BK15_Threshold_bk15SemanticSchedule_leafCount
import Theorems.hex_80.hex_63.Thm_QEC_Distillation_BK15_Threshold_bk15SemanticSchedule_realizesRun
import Theorems.hex_44.hex_c8.Thm_QEC_Distillation_BK15_Threshold_sourceAReturnedH_referenceSquaredOverlap
import Theorems.hex_25.hex_48.Thm_QEC_Distillation_OneQubitMagic_density_exists_rankOne_ensemble
import Theorems.hex_76.hex_46.Thm_QEC_Distillation_OneQubitMagic_hMagicState_eq_sourceHDensity
import Theorems.hex_f7.hex_08.Thm_QEC_Distillation_OneQubitMagic_hProjector_isSymmetricProjection
import Theorems.hex_88.hex_1e.Thm_QEC_Distillation_OneQubitMagic_projectionSquaredOverlap_nonneg
import Theorems.hex_d7.hex_34.Thm_QEC_Distillation_OneQubitMagic_rankOne_ensemble_norm_sq_sum_one
import Theorems.hex_15.hex_1f.Thm_QEC_Distillation_OneQubitMagic_sourceHDensity_toOperator
import Theorems.hex_59.hex_f0.Thm_QEC_Distillation_OneQubitMagic_trace_mul_rankOne
import Theorems.hex_df.hex_c3.Thm_QEC_Distillation_bk15IdealReturnedHOutput_eq_hMagicState
import Theorems.hex_1e.hex_1f.Thm_QEC_Semantics_DensityOperator_traceNorm_eq_one
import Theorems.hex_4f.hex_a5.Thm_QEC_Semantics_traceNorm_add_le
import Theorems.hex_59.hex_9b.Thm_QEC_Semantics_traceNorm_eq_zero_iff
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
import Theorems.hex_33.hex_98.Thm_QEC_Semantics_traceNorm_smul
import Theorems.hex_68.hex_5e.Thm_QEC_Semantics_traceNorm_sum_le
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
private theorem resourceProof_traceNorm_rankOne_le (x y : QubitSpace) :
    traceNorm (InnerProductSpace.rankOne Complex x y).toLinearMap ≤ ‖x‖ * ‖y‖ := by
  change ‖tracePairing (InnerProductSpace.rankOne Complex x y).toLinearMap‖ ≤ ‖x‖ * ‖y‖
  apply (tracePairing (InnerProductSpace.rankOne Complex x y).toLinearMap).opNorm_le_bound
  · positivity
  · intro B
    rw [show tracePairing (InnerProductSpace.rankOne Complex x y).toLinearMap B =
        inner Complex y (B x) by
      change LinearMap.trace Complex QubitSpace
          (B.toLinearMap * (InnerProductSpace.rankOne Complex x y).toLinearMap) = _
      rw [show B.toLinearMap * (InnerProductSpace.rankOne Complex x y).toLinearMap =
          (InnerProductSpace.rankOne Complex (B x) y).toLinearMap by
        ext z
        simp]
      exact InnerProductSpace.trace_rankOne (B x) y]
    calc
      ‖inner Complex y (B x)‖ ≤ ‖y‖ * ‖B x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖B‖ * ‖x‖) := by
        gcongr
        exact B.le_opNorm x
      _ = (‖x‖ * ‖y‖) * ‖B‖ := by ring

private def resourceProof_hOrthogonalPart (u : QubitSpace) : QubitSpace :=
  u - inner Complex sourceHState u • sourceHState

private theorem resourceProof_hOrthogonalPart_split (u : QubitSpace) :
    u = inner Complex sourceHState u • sourceHState + resourceProof_hOrthogonalPart u := by
  simp [resourceProof_hOrthogonalPart]

private theorem resourceProof_hOrthogonalPart_inner (u : QubitSpace) :
    inner Complex sourceHState (resourceProof_hOrthogonalPart u) = 0 := by
  simp [resourceProof_hOrthogonalPart, inner_sub_right, inner_smul_right,
    sourceHState_inner_self]

private theorem resourceProof_hOrthogonalPart_norm_sq (u : QubitSpace) :
    ‖resourceProof_hOrthogonalPart u‖ ^ 2 = ‖u‖ ^ 2 - ‖inner Complex sourceHState u‖ ^ 2 := by
  rw [resourceProof_hOrthogonalPart, norm_sub_sq (𝕜 := Complex), norm_smul, sourceHState_norm]
  have hinner :
      (inner Complex u (inner Complex sourceHState u • sourceHState)).re =
        ‖inner Complex sourceHState u‖ ^ 2 := by
    rw [inner_smul_right]
    have hconj : inner Complex u sourceHState =
        starRingEnd Complex (inner Complex sourceHState u) :=
      (inner_conj_symm u sourceHState).symm
    rw [hconj]
    change ((inner Complex sourceHState u) *
      starRingEnd Complex (inner Complex sourceHState u)).re =
        ‖inner Complex sourceHState u‖ ^ 2
    rw [Complex.mul_conj]
    simpa using Complex.normSq_eq_norm_sq (inner Complex sourceHState u)
  change ‖u‖ ^ 2 - 2 *
      (inner Complex u (inner Complex sourceHState u • sourceHState)).re +
      (‖inner Complex sourceHState u‖ * 1) ^ 2 =
        ‖u‖ ^ 2 - ‖inner Complex sourceHState u‖ ^ 2
  rw [hinner]
  ring

private theorem resourceProof_rankOne_sub_hComponent (u : QubitSpace) :
    (InnerProductSpace.rankOne Complex u u).toLinearMap -
        (InnerProductSpace.rankOne Complex
          (inner Complex sourceHState u • sourceHState)
          (inner Complex sourceHState u • sourceHState)).toLinearMap =
      (InnerProductSpace.rankOne Complex (resourceProof_hOrthogonalPart u) u).toLinearMap +
        (InnerProductSpace.rankOne Complex
          (inner Complex sourceHState u • sourceHState)
          (resourceProof_hOrthogonalPart u)).toLinearMap := by
  let a : QubitSpace := inner Complex sourceHState u • sourceHState
  let v : QubitSpace := resourceProof_hOrthogonalPart u
  have hu : u = a + v := resourceProof_hOrthogonalPart_split u
  change (InnerProductSpace.rankOne Complex u u).toLinearMap -
      (InnerProductSpace.rankOne Complex a a).toLinearMap =
    (InnerProductSpace.rankOne Complex v u).toLinearMap +
      (InnerProductSpace.rankOne Complex a v).toLinearMap
  calc
    (InnerProductSpace.rankOne Complex u u).toLinearMap -
        (InnerProductSpace.rankOne Complex a a).toLinearMap =
      (InnerProductSpace.rankOne Complex (a + v) (a + v)).toLinearMap -
        (InnerProductSpace.rankOne Complex a a).toLinearMap := by rw [← hu]
    _ = (InnerProductSpace.rankOne Complex v (a + v)).toLinearMap +
        (InnerProductSpace.rankOne Complex a v).toLinearMap := by
      apply LinearMap.ext
      intro x
      change inner Complex (a + v) x • (a + v) - inner Complex a x • a =
        inner Complex (a + v) x • v + inner Complex v x • a
      rw [inner_add_left]
      module
    _ = (InnerProductSpace.rankOne Complex v u).toLinearMap +
        (InnerProductSpace.rankOne Complex a v).toLinearMap := by rw [hu]

private theorem resourceProof_rankOne_sub_hComponent_trace_bound (u : QubitSpace) :
    traceNorm ((InnerProductSpace.rankOne Complex u u).toLinearMap -
        (InnerProductSpace.rankOne Complex
          (inner Complex sourceHState u • sourceHState)
          (inner Complex sourceHState u • sourceHState)).toLinearMap) ≤
      2 * ‖u‖ * ‖resourceProof_hOrthogonalPart u‖ := by
  rw [resourceProof_rankOne_sub_hComponent]
  calc
    traceNorm
        ((InnerProductSpace.rankOne Complex (resourceProof_hOrthogonalPart u) u).toLinearMap +
          (InnerProductSpace.rankOne Complex
            (inner Complex sourceHState u • sourceHState)
            (resourceProof_hOrthogonalPart u)).toLinearMap) ≤
        traceNorm ((InnerProductSpace.rankOne Complex (resourceProof_hOrthogonalPart u) u).toLinearMap) +
          traceNorm ((InnerProductSpace.rankOne Complex
            (inner Complex sourceHState u • sourceHState)
            (resourceProof_hOrthogonalPart u)).toLinearMap) := traceNorm_add_le _ _
    _ ≤ ‖resourceProof_hOrthogonalPart u‖ * ‖u‖ +
          (‖inner Complex sourceHState u‖ * ‖resourceProof_hOrthogonalPart u‖) := by
      apply add_le_add
      · exact resourceProof_traceNorm_rankOne_le _ _
      · calc
          traceNorm ((InnerProductSpace.rankOne Complex
              (inner Complex sourceHState u • sourceHState)
              (resourceProof_hOrthogonalPart u)).toLinearMap) ≤
            ‖inner Complex sourceHState u • sourceHState‖ *
              ‖resourceProof_hOrthogonalPart u‖ := resourceProof_traceNorm_rankOne_le _ _
          _ = ‖inner Complex sourceHState u‖ *
              ‖resourceProof_hOrthogonalPart u‖ := by rw [norm_smul, sourceHState_norm, mul_one]
    _ ≤ ‖resourceProof_hOrthogonalPart u‖ * ‖u‖ + ‖u‖ * ‖resourceProof_hOrthogonalPart u‖ := by
      gcongr
      calc
        ‖inner Complex sourceHState u‖ ≤ ‖sourceHState‖ * ‖u‖ :=
          norm_inner_le_norm _ _
        _ = ‖u‖ := by rw [sourceHState_norm, one_mul]
    _ = 2 * ‖u‖ * ‖resourceProof_hOrthogonalPart u‖ := by ring

private theorem resourceProof_hReferenceProjector_eq_sourceH :
    hProjector hReference =
      (InnerProductSpace.rankOne Complex sourceHState sourceHState).toLinearMap := by
  rw [show hProjector hReference = hMagicState.toOperator by
    change blochProjector (hBlochOfDirection hReference) = blochProjector hBloch
    congr 1
    funext axis
    fin_cases axis <;>
      norm_num [hReference, hBlochOfDirection, hBloch, signedCoordinateValue],
    hMagicState_eq_sourceHDensity, sourceHDensity_toOperator]

private theorem resourceProof_rankOne_hComponent_eq_smul_hMagicState (u : QubitSpace) :
    (InnerProductSpace.rankOne Complex
      (inner Complex sourceHState u • sourceHState)
      (inner Complex sourceHState u • sourceHState)).toLinearMap =
      (‖inner Complex sourceHState u‖ ^ 2 : Complex) • hMagicState.toOperator := by
  rw [hMagicState_eq_sourceHDensity, sourceHDensity_toOperator]
  apply LinearMap.ext
  intro x
  let a : Complex := inner Complex sourceHState u
  change inner Complex (a • sourceHState) x • (a • sourceHState) =
    (‖a‖ ^ 2 : Complex) • (inner Complex sourceHState x • sourceHState)
  rw [inner_smul_left]
  have hcc : starRingEnd Complex a * a = (‖a‖ ^ 2 : Complex) := by
    calc
      starRingEnd Complex a * a = (Complex.normSq a : Complex) :=
        Complex.normSq_eq_conj_mul_self.symm
      _ = (‖a‖ ^ 2 : Complex) := by
        rw [Complex.normSq_eq_norm_sq]
        norm_cast
  change (starRingEnd Complex a * inner Complex sourceHState x) • a • sourceHState =
    (‖a‖ ^ 2 : Complex) • inner Complex sourceHState x • sourceHState
  have hs : (starRingEnd Complex a * inner Complex sourceHState x) * a =
      (‖a‖ ^ 2 : Complex) * inner Complex sourceHState x := by
    calc
      (starRingEnd Complex a * inner Complex sourceHState x) * a =
          (starRingEnd Complex a * a) * inner Complex sourceHState x := by ring
      _ = (‖a‖ ^ 2 : Complex) * inner Complex sourceHState x := by rw [hcc]
  simpa only [smul_smul] using
    congrArg (fun c : Complex => c • sourceHState) hs

private theorem resourceProof_qubit_traceNorm_sub_fixedPure_le_four_sqrt_infidelity
    (sigma : DensityOperator QubitSpace) :
    traceNorm (sigma.toOperator - hMagicState.toOperator) ≤
      4 * Real.sqrt
        (1 - projectionSquaredOverlap (hProjector hReference) sigma) := by
  classical
  rcases density_exists_rankOne_ensemble sigma with ⟨m, u, hensemble⟩
  have hnorm : ∑ i, ‖u i‖ ^ 2 = 1 :=
    rankOne_ensemble_norm_sq_sum_one sigma u hensemble
  have hoverlap :
      projectionSquaredOverlap (hProjector hReference) sigma =
        ∑ i, ‖inner Complex sourceHState (u i)‖ ^ 2 := by
    unfold projectionSquaredOverlap
    rw [hensemble, Finset.mul_sum]
    simp only [map_sum, trace_mul_rankOne]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [resourceProof_hReferenceProjector_eq_sourceH]
    change (inner Complex (u i)
      (inner Complex sourceHState (u i) • sourceHState)).re = _
    rw [inner_smul_right]
    have hconj : inner Complex (u i) sourceHState =
        starRingEnd Complex (inner Complex sourceHState (u i)) :=
      (inner_conj_symm (u i) sourceHState).symm
    rw [hconj, Complex.mul_conj]
    simpa using Complex.normSq_eq_norm_sq
      (inner Complex sourceHState (u i))
  set e : Real := 1 - projectionSquaredOverlap (hProjector hReference) sigma with he
  have horthsum : (∑ i, ‖resourceProof_hOrthogonalPart (u i)‖ ^ 2) = e := by
    rw [he]
    calc
      (∑ i, ‖resourceProof_hOrthogonalPart (u i)‖ ^ 2) =
          ∑ i, (‖u i‖ ^ 2 - ‖inner Complex sourceHState (u i)‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact resourceProof_hOrthogonalPart_norm_sq (u i)
      _ = (∑ i, ‖u i‖ ^ 2) -
          ∑ i, ‖inner Complex sourceHState (u i)‖ ^ 2 := by
        rw [Finset.sum_sub_distrib]
      _ = e := by rw [hnorm, ← hoverlap, he]
  have he_nonneg : 0 ≤ e := by
    rw [← horthsum]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have he_le_one : e ≤ 1 := by
    rw [he]
    have := projectionSquaredOverlap_nonneg (hProjector hReference) sigma
      (hProjector_isSymmetricProjection hReference)
    linarith
  have he_le_sqrt : e ≤ Real.sqrt e := by
    apply (Real.le_sqrt he_nonneg he_nonneg).mpr
    nlinarith
  have hcross : (∑ i, ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) ≤ Real.sqrt e := by
    calc
      (∑ i, ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) ≤
          Real.sqrt (∑ i, ‖u i‖ ^ 2) *
            Real.sqrt (∑ i, ‖resourceProof_hOrthogonalPart (u i)‖ ^ 2) := by
        simpa using (Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
          (fun i => ‖u i‖) (fun i => ‖resourceProof_hOrthogonalPart (u i)‖))
      _ = Real.sqrt e := by rw [hnorm, horthsum]; norm_num
  have hcomponents :
      (∑ i, (InnerProductSpace.rankOne Complex
        (inner Complex sourceHState (u i) • sourceHState)
        (inner Complex sourceHState (u i) • sourceHState)).toLinearMap) =
        (projectionSquaredOverlap (hProjector hReference) sigma : Complex) •
          hMagicState.toOperator := by
    have hsumC : (∑ i, (‖inner Complex sourceHState (u i)‖ ^ 2 : Complex)) =
        (projectionSquaredOverlap (hProjector hReference) sigma : Complex) := by
      exact_mod_cast hoverlap.symm
    rw [show (∑ i, (InnerProductSpace.rankOne Complex
        (inner Complex sourceHState (u i) • sourceHState)
        (inner Complex sourceHState (u i) • sourceHState)).toLinearMap) =
        ∑ i, (‖inner Complex sourceHState (u i)‖ ^ 2 : Complex) •
          hMagicState.toOperator by
      apply Finset.sum_congr rfl
      intro i hi
      exact resourceProof_rankOne_hComponent_eq_smul_hMagicState (u i)]
    rw [← Finset.sum_smul, hsumC]
  let remainder : Fin m → Operator QubitSpace := fun i =>
    (InnerProductSpace.rankOne Complex (u i) (u i)).toLinearMap -
      (InnerProductSpace.rankOne Complex
        (inner Complex sourceHState (u i) • sourceHState)
        (inner Complex sourceHState (u i) • sourceHState)).toLinearMap
  have hdiff : sigma.toOperator - hMagicState.toOperator =
      (∑ i, remainder i) -
        (e : Complex) • hMagicState.toOperator := by
    change sigma.toOperator - hMagicState.toOperator =
      (∑ i, ((InnerProductSpace.rankOne Complex (u i) (u i)).toLinearMap -
        (InnerProductSpace.rankOne Complex
          (inner Complex sourceHState (u i) • sourceHState)
          (inner Complex sourceHState (u i) • sourceHState)).toLinearMap)) -
        (e : Complex) • hMagicState.toOperator
    rw [hensemble, Finset.sum_sub_distrib, hcomponents, he]
    push_cast
    module
  have htermTrace (i : Fin m) :
      traceNorm (remainder i) ≤ 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖ := by
    exact resourceProof_rankOne_sub_hComponent_trace_bound (u i)
  have hsumTrace : traceNorm (∑ i, remainder i) ≤
      ∑ i, 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖ := by
    calc
      traceNorm (∑ i, remainder i) ≤ ∑ i, traceNorm (remainder i) := by
        simpa using traceNorm_sum_le (H := QubitSpace) Finset.univ remainder
      _ ≤ ∑ i, 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖ := by
        exact Finset.sum_le_sum fun i _ => htermTrace i
  have htailTrace : traceNorm ((e : Complex) • hMagicState.toOperator) = e := by
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg he_nonneg, DensityOperator.traceNorm_eq_one]
    norm_num
  have hfirst : traceNorm ((∑ i, remainder i) -
      (e : Complex) • hMagicState.toOperator) ≤ traceNorm (∑ i, remainder i) + e := by
    rw [sub_eq_add_neg]
    calc
      traceNorm ((∑ i, remainder i) + -((e : Complex) • hMagicState.toOperator)) ≤
          traceNorm (∑ i, remainder i) +
            traceNorm (-((e : Complex) • hMagicState.toOperator)) :=
        traceNorm_add_le _ _
      _ = traceNorm (∑ i, remainder i) + e := by
        rw [traceNorm_neg, htailTrace]
  have hsecond :
      (∑ i, 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) + e ≤
        2 * Real.sqrt e + e := by
    apply add_le_add_left
    calc
      (∑ i, 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) =
          ∑ i, 2 * (‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * ∑ i, ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖ :=
        by rw [Finset.mul_sum]
      _ ≤ 2 * Real.sqrt e :=
        mul_le_mul_of_nonneg_left hcross (by norm_num)
  calc
    traceNorm (sigma.toOperator - hMagicState.toOperator) =
        traceNorm ((∑ i, remainder i) -
          (e : Complex) • hMagicState.toOperator) := congrArg traceNorm hdiff
    _ ≤ traceNorm (∑ i, remainder i) + e := hfirst
    _ ≤ (∑ i, 2 * ‖u i‖ * ‖resourceProof_hOrthogonalPart (u i)‖) + e := by
      exact add_le_add_left hsumTrace _
    _ ≤ 2 * Real.sqrt e + e := hsecond
    _ ≤ 4 * Real.sqrt e := by nlinarith
    _ = 4 * Real.sqrt
        (1 - projectionSquaredOverlap (hProjector hReference) sigma) := by rw [he]

theorem solution
    (rho : DensityOperator QubitSpace)
    (hfidelity : BK15.Threshold.FStar < hFidelity rho)
    (eta : Real) (heta : 0 < eta) :
    ∃ rounds : Nat,
      traceNorm
        ((BK15.Threshold.bk15AcceptedRunHOutput rho rounds).toOperator -
          hMagicState.toOperator) < eta ∧
        (BK15.Threshold.bk15HInputError rho = 0 ∨
          ∃ (hpositive : 0 < BK15.Threshold.bk15HInputError rho)
            (hthreshold : BK15.Threshold.bk15HInputError rho <
              BK15.Threshold.epsilonStar) (depth : Nat),
            rounds = depth + 1 ∧
            BK15.Threshold.BK15SemanticSchedule.leafCount
                (BK15.Threshold.bk15CompleteSemanticSchedule
                  rho hpositive hthreshold (depth + 1)) =
              15 ^ (depth + 1) ∧
            BK15.Threshold.BK15SemanticSchedule.rootInput
                (BK15.Threshold.bk15CompleteSemanticSchedule
                  rho hpositive hthreshold (depth + 1)) =
              (BK15.Protocol.bk15Run
                (BK15.Threshold.bk15IterationEpsilon
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth)
                (BK15.Threshold.bk15Iteration_pos_and_lt_epsilonStar
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth).1).noisyInput ∧
            BK15.Threshold.BK15SemanticSchedule.preparedInput
                (BK15.Threshold.bk15CompleteSemanticSchedule
                  rho hpositive hthreshold (depth + 1)) =
              (BK15.Protocol.bk15Run
                (BK15.Threshold.bk15IterationEpsilon
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth)
                (BK15.Threshold.bk15Iteration_pos_and_lt_epsilonStar
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth).1).prepareInput
                ((BK15.Protocol.bk15Run
                  (BK15.Threshold.bk15IterationEpsilon
                    (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth)
                  (BK15.Threshold.bk15Iteration_pos_and_lt_epsilonStar
                    (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth).1).noisyInput) ∧
            BK15.Threshold.BK15SemanticSchedule.rootOutput
                (BK15.Threshold.bk15CompleteSemanticSchedule
                  rho hpositive hthreshold (depth + 1)) =
              (BK15.Protocol.bk15Run
                (BK15.Threshold.bk15IterationEpsilon
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth)
                (BK15.Threshold.bk15Iteration_pos_and_lt_epsilonStar
                  (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth).1).acceptedOutput ∧
            BK15.Threshold.bk15AcceptedRunHOutput rho (depth + 1) =
              BK15.NoisyInput.sourceA0Transport.symm.conjDensity
                (BK15.Threshold.BK15SemanticSchedule.rootOutput
                  (BK15.Threshold.bk15CompleteSemanticSchedule
                    rho hpositive hthreshold (depth + 1)))) := by
  have hthreshold : BK15.Threshold.bk15HInputError rho <
      BK15.Threshold.epsilonStar :=
    BK15.Threshold.bk15HInputError_lt_epsilonStar_of_FStar_lt rho hfidelity
  by_cases hzero : BK15.Threshold.bk15HInputError rho = 0
  · refine ⟨0, ?_, Or.inl hzero⟩
    have hnotstrict : ¬ (0 < BK15.Threshold.bk15HInputError rho ∧
        BK15.Threshold.bk15HInputError rho < BK15.Threshold.epsilonStar) := by
      rintro ⟨hpositive, _⟩
      linarith
    have hreturned : BK15.Threshold.bk15AcceptedRunHOutput rho 0 =
        BK15.Threshold.bk15IdealReturnedHOutput := by
      simp [BK15.Threshold.bk15AcceptedRunHOutput, hnotstrict, hzero]
    rw [hreturned, bk15IdealReturnedHOutput_eq_hMagicState, sub_self]
    rw [(traceNorm_eq_zero_iff (0 : Operator QubitSpace)).2 rfl]
    exact heta
  · have hpositive : 0 < BK15.Threshold.bk15HInputError rho :=
      lt_of_le_of_ne (BK15.Threshold.bk15HInputError_nonneg rho) (Ne.symm hzero)
    let delta : Real := (eta / 8) ^ 2
    have hdelta : 0 < delta := by
      dsimp [delta]
      exact sq_pos_of_pos (by positivity)
    obtain ⟨depth, hdepth⟩ := BK15.Threshold.bk15Iteration_eventually_lt
      (BK15.Threshold.bk15HInputError rho) delta hpositive hthreshold hdelta
    have hacceptedError : BK15.NoisyInput.aInputError
        (BK15.Threshold.bk15AcceptedLayer
          (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth) =
        BK15.Threshold.bk15Iteration
          (BK15.Threshold.bk15HInputError rho) (depth + 1) := by
      simpa [BK15.Protocol.bk15OutputError] using
        (BK15.Threshold.bk15AcceptedLayer_error_eq_iteration_succ
          (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth)
    have hrootError : BK15.NoisyInput.aInputError
        (BK15.Threshold.BK15SemanticSchedule.rootOutput
          (BK15.Threshold.bk15CompleteSemanticSchedule
            rho hpositive hthreshold (depth + 1))) < delta := by
      calc
        BK15.NoisyInput.aInputError
            (BK15.Threshold.BK15SemanticSchedule.rootOutput
              (BK15.Threshold.bk15CompleteSemanticSchedule
                rho hpositive hthreshold (depth + 1))) =
            BK15.NoisyInput.aInputError
              (BK15.Threshold.bk15AcceptedLayer
                (BK15.Threshold.bk15HInputError rho) hpositive hthreshold depth) := by
              rfl
        _ = BK15.Threshold.bk15Iteration
            (BK15.Threshold.bk15HInputError rho) (depth + 1) := hacceptedError
        _ ≤ BK15.Threshold.bk15Iteration
            (BK15.Threshold.bk15HInputError rho) depth :=
          BK15.Threshold.bk15Iteration_antitone
            (BK15.Threshold.bk15HInputError rho) hpositive hthreshold
            (Nat.le_succ depth)
        _ < delta := hdepth
    have hrefError : 1 - projectionSquaredOverlap (hProjector hReference)
        (BK15.Threshold.bk15AcceptedRunHOutput rho (depth + 1)) < delta := by
      rw [BK15.Threshold.bk15AcceptedRunHOutput_succ_eq_semanticSchedule
        rho hpositive hthreshold depth,
        BK15.Threshold.sourceAReturnedH_referenceSquaredOverlap]
      simpa [BK15.NoisyInput.aInputError] using hrootError
    have hsqrt : Real.sqrt delta = eta / 8 := by
      rw [show delta = (eta / 8) ^ 2 by rfl, Real.sqrt_sq_eq_abs,
        abs_of_pos (by positivity)]
    have htrace : traceNorm
        ((BK15.Threshold.bk15AcceptedRunHOutput rho (depth + 1)).toOperator -
          hMagicState.toOperator) < eta := by
      calc
        traceNorm
            ((BK15.Threshold.bk15AcceptedRunHOutput rho (depth + 1)).toOperator -
              hMagicState.toOperator) ≤
            4 * Real.sqrt
              (1 - projectionSquaredOverlap (hProjector hReference)
                (BK15.Threshold.bk15AcceptedRunHOutput rho (depth + 1))) :=
          resourceProof_qubit_traceNorm_sub_fixedPure_le_four_sqrt_infidelity _
        _ ≤ 4 * Real.sqrt delta :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (le_of_lt hrefError)) (by norm_num)
        _ = eta / 2 := by rw [hsqrt]; ring
        _ < eta := by linarith
    have hrealization := BK15.Threshold.bk15SemanticSchedule_realizesRun
      rho hpositive hthreshold depth
    refine ⟨depth + 1, htrace, Or.inr ⟨hpositive, hthreshold, depth, rfl,
      BK15.Threshold.bk15SemanticSchedule_leafCount rho hpositive hthreshold
        (depth + 1), hrealization.2.1, hrealization.2.2.1,
      hrealization.2.2.2, ?_⟩⟩
    exact BK15.Threshold.bk15AcceptedRunHOutput_succ_eq_semanticSchedule
      rho hpositive hthreshold depth
