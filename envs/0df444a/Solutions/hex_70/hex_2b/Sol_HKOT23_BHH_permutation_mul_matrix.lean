-- Prove2me | solution 1 for HKOT23.BHH.permutation_mul_matrix
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:30.695367+00:00
-- url     : https://prove2.me/submissions/6c72c521-596b-4ae5-a5a2-7ece71b9cbfa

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)
theorem solution {d r : ℕ} (π : Equiv.Perm (Fin r))
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (i j : Fin r → Fin d) :
    (permutationOp d r π*M) i j=M (i ∘ π) j := by
  classical
  have he (q : Fin r → Fin d) : i=q ∘ π.symm ↔ q=i ∘ π := by
    constructor
    · intro h
      funext a
      simpa only [Function.comp_apply,π.symm_apply_apply] using (congrFun h (π a)).symm
    · intro h
      funext a
      simpa only [Function.comp_apply,π.apply_symm_apply] using (congrFun h (π.symm a)).symm
  simp only [Matrix.mul_apply,permutationOp,he,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
