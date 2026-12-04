-- Prove2me | solution 1 for HKOT23.finite_tomography_matrix_and_decoder
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T11:46:50.158265+00:00
-- url     : https://prove2.me/submissions/b166f59e-073b-47b4-86e9-651986ee17fd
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
import Theorems.hex_8d.hex_0c.Thm_HKOT23_rounded_projector_statistical_bound
import Theorems.hex_8e.hex_48.Thm_HKOT23_finite_tomography_rounded_batch_compilation
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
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
          ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
            1-((2:ℝ)^b)⁻¹^100 ≤
              (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
                  (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
                    ∑ z : Z,
                      if valid z ∧ ‖A z-rankOne ℂ (F u) (F u)‖ ≤ Real.sqrt τ/1000
                      then Complex.normSq (P.post.unitary z (P.input r x)) else 0 := by
  classical
  obtain ⟨C,hC,k,hcompiler⟩ := finite_tomography_rounded_batch_compilation
  refine ⟨C,hC,k,?_⟩
  intro b hb τ hτ hτ'
  obtain ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hbits,hcert⟩ := hcompiler b hb τ hτ hτ'
  let d := 2^b
  let F : EuclideanSpace ℂ (Qubits b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
  let r0 := Real.sqrt τ/2000
  obtain ⟨kpow,A,jmax,valid,hpow,hdecode,H,μ,R,hμ,hmpos,hSamples,hR,hTPE,hdom⟩ := hcert
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨m,P,hsem,hm,hseed,hbasis,hselect,hpost,hbits,kpow,A,jmax,valid,hpow,hdecode,?_⟩
  intro u hu
  have hd : 0 < d := Nat.two_pow_pos b
  have hr0 : 0 < r0 := by
    exact div_pos (Real.sqrt_pos.mpr hτ) (by norm_num)
  have hr1 : r0 ≤ 1 := by
    change Real.sqrt τ/2000 ≤ 1
    have hh := Real.sq_sqrt hτ.le
    nlinarith [Real.sqrt_nonneg τ]
  have huF : ‖F u‖=1 := (F.norm_map u).trans hu
  have htail := rounded_projector_statistical_bound hd H μ (F u) huF m r0 hr0 hr1 hSamples hmpos
    R hR hTPE
  have hdim : (d:ℝ) = (2:ℝ)^b := by simp [d]
  have hd100 : 1/(d:ℝ)^100 = ((2:ℝ)^b)⁻¹^100 := by rw [hdim, inv_pow, one_div]
  rw [hd100] at htail
  have hbound := hdom u hu
  exact le_trans (sub_le_sub_left htail _) hbound
