-- Prove2me | solution 1 for HKOT23.BHH.adjacentQubitGeneratedGroup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:23.343028+00:00
-- url     : https://prove2.me/submissions/6845b6f1-5f8d-47fa-874c-a7a9f3e4206f

import Definitions.hex_d6.hex_94.Def_HKOT23Verified_HKOT23AdjacentQubitGeneration
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_cc.hex_c6.Thm_HKOT23_BHH_smallGateGeneratedGroup_succ
import Theorems.hex_43.hex_22.Thm_HKOT23_BHH_smallGate_le_adjacent
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (n : ℕ) :
    HKOT23.BHH.adjacentQubitGeneratedGroup (b := n+2) (by omega)=⊤ := by
  apply top_unique
  have h := HKOT23.BHH.smallGate_le_adjacent n
  have hs : HKOT23.BHH.smallGateGeneratedGroup (n+2)=⊤ := HKOT23.BHH.smallGateGeneratedGroup_succ (n+1)
  rwa [hs] at h
