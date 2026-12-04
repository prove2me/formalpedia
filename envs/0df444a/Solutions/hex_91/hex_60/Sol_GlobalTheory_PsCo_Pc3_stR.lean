-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.stR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:12.339047+00:00
-- url     : https://prove2.me/submissions/dd3f8dcc-8c56-4e0e-a928-1792ef14ae4c

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_5d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInvStatement
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement
import Definitions.hex_0f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevelStatement
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
import Theorems.hex_42.hex_14.Thm_GlobalTheory_T_isCompact_pseudoUnitary_offDiag_norm_sublevel
import Theorems.hex_6d.hex_90.Thm_GlobalTheory_T_offDiagBlockNorm_mul_invariant
import Theorems.hex_79.hex_00.Thm_GlobalTheory_T_pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution : StR := by
  intro n ε
  obtain ⟨hcont, hinv⟩ := GlobalTheory.T.offDiagBlockNorm_mul_invariant n ε
  exact ⟨hcont, hinv, GlobalTheory.T.pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact n ε, GlobalTheory.T.isCompact_pseudoUnitary_offDiag_norm_sublevel n ε⟩
end GlobalTheory.PsCo.Pc3
