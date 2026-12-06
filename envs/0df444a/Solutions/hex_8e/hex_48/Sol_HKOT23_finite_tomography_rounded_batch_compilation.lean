-- Prove2me | solution 1 for HKOT23.finite_tomography_rounded_batch_compilation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:36:11.978056+00:00
-- url     : https://prove2.me/submissions/bb938dd4-2877-4e6c-8030-75d55122de87
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Theorems.hex_7a.hex_63.Thm_HKOT23_measuredBatchLaw_circuit_seed
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_9f.hex_0b.Thm_HKOT23_finite_tomography_executable_rounded_batch

set_option autoImplicit false
set_option maxHeartbeats 1300000
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal
open Classical in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ (m : ℕ) (P : HKOT23.PureTomography b m),
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        let d := 2^b
        let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
        let Z := Qubits (P.seedBits+m*b+P.workspace)
        ∃ (kpow : ℕ) (A : Z → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
          (jmax : Z → Fin d) (valid : Z → Prop),
          400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
          (∀ z, valid z → IsSelfAdjoint (A z) ∧
            (∀ i, ‖((A z)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
              ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
            ‖F (P.rawEstimate z) - ((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖ ≤
              (Real.sqrt τ/48) * ‖((A z)^(kpow+1)) (section5_coordinate_ket (jmax z))‖) ∧
          let r0 := Real.sqrt τ/2000
          let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
          let lam := (((1/(d:ℝ)^100)/2)*r0^(2*p))/
            (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
          ∃ (H : IncoherentPurity.Adaptive.HaarBasis d)
            (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            IsProbabilityMeasure μ ∧ 0 < m ∧
            16*145920*(204*(d:ℝ))/r0^2 ≤ (m:ℝ) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            (∀ s : ℕ, s ≤ 2*p →
              ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              1 - (HKOT23.measuredBatchLaw m μ (F u)).real
                {x | 2*r0 < ‖Matrix.vecMulVec (F u).ofLp (star (F u).ofLp) -
                  ((((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1)‖} ≤
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                  ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
                    (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
                      ∑ z : Z,
                        if valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
                        then Complex.normSq (P.post.unitary z (P.input r x)) else 0 := by
  classical
  obtain ⟨C,hC,k,hcompiler⟩ := finite_tomography_executable_rounded_batch
  refine ⟨C,hC,k,?_⟩
  intro b hb τ hτ hτ'
  obtain ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hbits,hcert⟩ :=
    hcompiler b hb τ hτ hτ'
  let d := 2^b
  let F : EuclideanSpace ℂ (Qubits b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
  let r0 := Real.sqrt τ/2000
  obtain ⟨kpow,A,jmax,valid,hpow,hdecode,H,μ,R,hμ,hmpos,hSamples,hR,hTPE,
    h,seed,V,hμeq,hexe⟩ := hcert
  refine ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hbits,kpow,A,jmax,valid,hpow,
    hdecode,H,μ,R,hμ,hmpos,hSamples,hR,hTPE,?_⟩
  intro u hu
  letI : IsProbabilityMeasure μ := hμ
  have huF : ‖F u‖ = 1 := (F.norm_map u).trans hu
  letI : IsProbabilityMeasure (measuredPairLaw μ (F u)) :=
    measuredPairLaw_probability μ (F u) huF
  letI : IsProbabilityMeasure (measuredBatchLaw m μ (F u)) := by
    unfold measuredBatchLaw
    infer_instance
  let X := Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d
  let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
  let rounded (x : X) := (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
  let bad : Set X := {x | 2*r0 < ‖B - rounded x‖}
  obtain ⟨hMeas,hBad,hBorn,hEval⟩ := hexe u hu
  have hmBad : MeasurableSet bad := hBad
  change 1 - (measuredBatchLaw m μ (F u)).real bad ≤ _
  rw [← probReal_compl_eq_one_sub (μ := measuredBatchLaw m μ (F u)) hmBad,
    measuredBatchLaw_circuit_seed P seed V μ hμeq u hu badᶜ hmBad.compl hMeas hBorn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro x _
  let outcome (j : Fin m) :=
    Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))
  let mass z := if valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
    then Complex.normSq (P.post.unitary z (P.input r x)) else 0
  have ho : 0 ≤ ∏ j, outcome j := Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hn z : 0 ≤ mass z := by
    dsimp [mass]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  by_cases hg : (fun j => (V (seed r j),bitsEquivFin b (x j))) ∈ badᶜ
  · rw [if_pos hg]
    calc
      _ = (∏ j, outcome j) * 1 := (mul_one _).symm
      _ ≤ (∏ j, outcome j) * ∑ z, mass z := by
        apply mul_le_mul_of_nonneg_left _ ho
        obtain ⟨z,hv,h1,herr⟩ := hEval r x
        have hg' : ¬ 2*r0 < ‖B - rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := hg
        have hc : 2*r0 = Real.sqrt τ/1000 := by dsimp [r0]; ring
        have hz : ‖A z - rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000 := by
          rw [herr, ← hc]
          exact le_of_not_gt hg'
        have hgood : valid z ∧ ‖A z - rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000 := ⟨hv,hz⟩
        have hmass : mass z = 1 := by
          dsimp only [mass]
          rw [if_pos hgood, h1]
        rw [← hmass]
        exact Finset.single_le_sum (fun z _ => hn z) (Finset.mem_univ z)
      _ = _ := rfl
  · rw [if_neg hg]
    exact mul_nonneg ho (Finset.sum_nonneg (fun z _ => hn z))
