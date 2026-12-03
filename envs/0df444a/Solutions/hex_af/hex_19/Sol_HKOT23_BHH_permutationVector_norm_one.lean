-- Prove2me | solution 1 for HKOT23.BHH.permutationVector_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:23.919604+00:00
-- url     : https://prove2.me/submissions/2473e514-39ad-4824-8864-c2e4b6d6c528

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_47.hex_0d.Thm_HKOT23_GKKT_permutationOp_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)





theorem permutationOp_conjTranspose (d r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (permutationOp d r σ).conjTranspose=(permutationOp d r σ).transpose := by
  classical
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,permutationOp]













end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)
theorem solution {d : ℕ} (hd : 0 < d) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    ‖HKOT23.BHH.permutationVector d r σ‖=1 := by
  have hU := HKOT23.GKKT.permutationOp_unitary d r σ
  have hmul : permutationOp d r σ*(permutationOp d r σ).transpose=1 := by
    rw [← HKOT23.BHH.permutationOp_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have he := HKOT23.BHH.permutationVector_inner hd r σ σ
  have hcast : ((Fintype.card (Fin r → Fin d):ℕ):ℂ)=(((d:ℝ)^r:ℝ):ℂ) := by simp
  rw [hmul,Matrix.trace_one,hcast] at he
  have hc : (1/(d:ℝ)^r) • (((d:ℝ)^r:ℝ):ℂ)=(1:ℂ) := by
    rw [Complex.real_smul,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (one_div_mul_cancel (by positivity : (d:ℝ)^r ≠ 0))
  rw [hc] at he
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (HKOT23.BHH.permutationVector d r σ)
  rw [he] at hn
  simp only [RCLike.one_re] at hn
  nlinarith [norm_nonneg (HKOT23.BHH.permutationVector d r σ)]
