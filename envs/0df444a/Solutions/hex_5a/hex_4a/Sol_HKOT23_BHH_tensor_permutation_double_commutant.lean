-- Prove2me | solution 1 for HKOT23.BHH.tensor_permutation_double_commutant
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:22.574854+00:00
-- url     : https://prove2.me/submissions/a59e964f-1efd-49f1-8728-3f0b715a2475

import Definitions.hex_07.hex_ea.Def_HKOT23Verified_HKOT23PermutationCommutant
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
import Theorems.hex_b4.hex_48.Thm_HKOT23_BHH_matrix_group_double_commutant
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ S : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ,
      (∀ π : Equiv.Perm (Fin r),Commute (permutationOp d r π) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range (permutationOp d r)) := by
  exact HKOT23.BHH.matrix_group_double_commutant (HKOT23.BHH.tensorPermutationHom d r) T hT
