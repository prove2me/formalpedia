-- Prove2me | solution 1 for QEC.Coding.StabilizerCode.exists_normalizer_anticommuting_witness_on_code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:42:33.548688+00:00
-- url     : https://prove2.me/submissions/522cc0b9-53c6-4a43-8f6c-c4e106367318

import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_37.hex_34.Def_QEC_Coding_Stabilizer_Symplectic
import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Definitions.hex_4f.hex_37.Def_QEC_Coding_Stabilizer_Detectability
import Theorems.hex_53.hex_7a.Thm_QEC_Coding_StabilizerCode_exists_inBinaryNormalizer_not_commutes
import Theorems.hex_71.hex_46.Thm_QEC_Coding_StabilizerCode_exists_nonzero_mem_code

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
universe u
open QEC.Coding.StabilizerCode
open PauliSymplectic
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Coding.StabilizerCode
theorem _root_.solution
    (Q : SourceValidBinary ι) (E : Binary ι)
    (hN : Q.1.InBinaryNormalizer E)
    (hnotS : ¬ Q.1.InGeneratedGroupUpToSign E) :
    ∃ F ψ,
      Q.1.InBinaryNormalizer F ∧
      ψ ∈ Q.1.code.carrier ∧ ψ ≠ 0 ∧ ¬ Commutes E F := by
  obtain ⟨F, hFN, hNotCommutes⟩ :=
    exists_inBinaryNormalizer_not_commutes Q.1 hN hnotS
  obtain ⟨ψ, hψ, hψne⟩ := exists_nonzero_mem_code Q
  exact ⟨F, ψ, hFN, hψ, hψne, hNotCommutes⟩
end QEC.Coding.StabilizerCode
