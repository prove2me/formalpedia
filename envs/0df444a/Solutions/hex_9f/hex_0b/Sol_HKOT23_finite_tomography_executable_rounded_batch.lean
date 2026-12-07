-- Prove2me | solution 1 for HKOT23.finite_tomography_executable_rounded_batch
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:28:25.853493+00:00
-- url     : https://prove2.me/submissions/86587847-ca04-4c1a-ab98-e6a7124192ed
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
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_ca.hex_57.Thm_HKOT23_rational_seeded_basis_batch
import Theorems.hex_2c.hex_1b.Thm_HKOT23_rounded_decoder_for_rational_seeded_batch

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
            ∃ (h : ℕ) (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
              (V : Qubits h → Matrix.unitaryGroup (Fin d) ℂ),
              μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r) ∧
              ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
                let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
                let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                  (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
                Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) ∧
                MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
                (∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
                  Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) ∧
                ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                  ∃ z : Z, valid z ∧
                    Complex.normSq (P.post.unitary z (P.input r x)) = 1 ∧
                    ‖A z - rankOne ℂ (F u) (F u)‖ =
                      ‖B - rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by
  classical
  obtain ⟨C,hC,k,hbatch⟩ := rational_seeded_basis_batch
  obtain ⟨C',hC',hCC,k',hkk,hdecode⟩ := rounded_decoder_for_rational_seeded_batch C hC k
  refine ⟨C',hC',k',?_⟩
  intro b hb τ hτ hτ'
  obtain ⟨m,P,hsem,hm,hseed,hbasis,hselect,hmPow,H,μ,h,seed,V,hμ,hmPos,hSamples,
    hTPE,hμeq,hBorn,L,h₀,loc,num,hL,h₀bound,hnum,hword⟩ := hbatch b hb τ hτ hτ'
  obtain ⟨workspace,width,f,post,re,im,hpost,hbits,kpow,A,jmax,valid,R,hpow,hcol,hR,hEval⟩ :=
    hdecode b hb τ hτ hτ' m P h seed V L h₀ loc num hm hmPow hL h₀bound hnum hword
  let Q : PureTomography b m :=
    ⟨P.seedBits, P.basisCircuit, P.selectionAncillas, P.selection, workspace, post, width, f, re, im⟩
  have hlog : 0 ≤ Real.log (1/τ) :=
    Real.log_nonneg ((le_div_iff₀ hτ).2 (by linarith))
  have hbbase : 1 ≤ (b:ℝ)+1 := by linarith [show 0 ≤ (b:ℝ) by positivity]
  have hp : ((b:ℝ)+1)^k ≤ ((b:ℝ)+1)^k' := pow_le_pow_right₀ hbbase hkk
  have hconst : C*((b:ℝ)+1)^k ≤ C'*((b:ℝ)+1)^k' :=
    mul_le_mul hCC hp (by positivity) hC'.le
  have hm' : (m:ℝ) ≤ C'*(2:ℝ)^b/τ := hm.trans (by gcongr)
  have hseed' : (Q.seedBits:ℝ) ≤ C'*(2:ℝ)^b/τ*(b+1)^k'*(1+Real.log (1/τ)) := by
    refine hseed.trans ?_
    gcongr
  have hbasis' (r : Qubits P.seedBits) (j : Fin m) :
      ((Q.basisCircuit r j).size : ℝ) ≤ C'*((b:ℝ)+1)^k'*(1+Real.log (1/τ)) := by
    exact (hbasis r j).trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  have hselect' : (Q.selection.size:ℝ)+(Q.seedBits:ℝ) ≤
      C'*(m:ℝ)*(b+1)^k'*(1+Real.log (1/τ)) := by
    refine hselect.trans ?_
    gcongr
  refine ⟨m,Q,hsem,hm',hseed',hbasis',hselect',hpost,hbits,kpow,A,jmax,valid,hpow,hcol,
    H,μ,R,hμ,hmPos,hSamples,hR,hTPE,h,seed,V,hμeq,?_⟩
  intro u hu
  obtain ⟨hmeas,hweight⟩ := hBorn u
  obtain ⟨hbad,hout⟩ := hEval u hu
  exact ⟨hmeas,hbad,hweight,hout⟩
