-- Prove2me | solution 1 for HKOT23.GKKT.normalized_leading_projector_trace_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:09:00.338251+00:00
-- url     : https://prove2.me/submissions/63c8a95e-3465-4d80-b40f-43796f3e3275

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_d6.Thm_HKOT23_GKKT_leading_eigenvalue_tail_le_trace_error
import Theorems.hex_40.hex_92.Thm_HKOT23_GKKT_spectral_truncation_tail_traceNorm
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm

theorem unitary_column_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (i : I) :
    (∑ j, Complex.normSq (U j i))=1 := by
  have he := unitary_born_sum U hU (ket i) (by simp [ket])
  simpa [ket, Matrix.mulVec, dotProduct] using he













end HKOT23.PureTomography

end
section
set_option autoImplicit false

namespace HKOT23





theorem columnProjector_trace {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    Matrix.trace (columnProjector V j) = 1 := by
  have h := PureTomography.unitary_column_sum V hV j
  have he : Matrix.trace (columnProjector V j) =
      ((∑ i, Complex.normSq (V i j) : ℝ) : ℂ) := by
    simp only [columnProjector, Matrix.trace, Matrix.vecMulVec, Matrix.of_apply,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    congr 1
    ext i
    exact mul_comm _ _
  rw [he,h]
  norm_num







end HKOT23

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem traceNorm_of_posSemidef {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A.PosSemidef) : WildeQIT.traceNorm A = A.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hA.isHermitian.eq,CFC.sqrt_mul_self A hA.nonneg]











theorem traceNorm_neg {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    WildeQIT.traceNorm (-A)=WildeQIT.traceNorm A := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg,neg_mul_neg]



end HKOT23.GKKT

end
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1)
    (i : Fin d) (hi1 : hσ.isHermitian.eigenvalues i ≤ 1)
    (hnorm : ‖σ‖=hσ.isHermitian.eigenvalues i)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (delta : ℝ)
    (hclose : WildeQIT.traceNorm (σ-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ delta) :
    WildeQIT.traceNorm (HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i-
      Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ 3*delta := by
  let P := HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i
  let value := hσ.isHermitian.eigenvalues i
  let M := value • P
  let rho := Matrix.vecMulVec u.ofLp (star u.ofLp)
  have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star
    (fun j => hσ.isHermitian.eigenvectorUnitary.val j i)
  have hPtrace : P.trace=1 := HKOT23.columnProjector_trace _ hσ.isHermitian.eigenvectorUnitary.property i
  have hdiff : P-M=(1-value) • P := by
    dsimp only [M]
    rw [sub_smul,one_smul]
  have hdiffP : (P-M).PosSemidef := by
    rw [hdiff]
    exact hP.smul (sub_nonneg.mpr hi1)
  have hfirst : WildeQIT.traceNorm (P-M)=1-value := by
    rw [HKOT23.GKKT.traceNorm_of_posSemidef _ hdiffP,hdiff,Matrix.trace_smul,hPtrace]
    simp [Complex.real_smul]
  have htail : WildeQIT.traceNorm (M-σ)=1-value := by
    have he := HKOT23.GKKT.traceNorm_neg (σ-M)
    rw [neg_sub] at he
    rw [he]
    exact HKOT23.GKKT.spectral_truncation_tail_traceNorm σ hσ htrace i
  have hmass := HKOT23.GKKT.leading_eigenvalue_tail_le_trace_error σ hσ i hnorm u hu delta hclose
  have hM : M.IsHermitian := hP.isHermitian.smul (IsSelfAdjoint.all value)
  have hMσ : (M-σ).IsHermitian := hM.sub hσ.isHermitian
  have hσrho : (σ-rho).IsHermitian :=
    hσ.isHermitian.sub (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  calc
    _ = WildeQIT.traceNorm ((P-M)+(M-σ)+(σ-rho)) := by congr 1; change P-rho=(P-M)+(M-σ)+(σ-rho); abel
    _ ≤ WildeQIT.traceNorm ((P-M)+(M-σ))+WildeQIT.traceNorm (σ-rho) :=
      HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ (hdiffP.isHermitian.add hMσ) hσrho
    _ ≤ WildeQIT.traceNorm (P-M)+WildeQIT.traceNorm (M-σ)+WildeQIT.traceNorm (σ-rho) :=
      add_le_add (HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ hdiffP.isHermitian hMσ) le_rfl
    _ ≤ 3*delta := by rw [hfirst,htail]; dsimp only [value]; linarith
