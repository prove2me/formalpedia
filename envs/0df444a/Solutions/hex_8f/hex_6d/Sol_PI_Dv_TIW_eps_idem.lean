-- Prove2me | solution 1 for PI.Dv.TIW.eps_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T10:10:44.757027+00:00
-- url     : https://prove2.me/submissions/5a79aa27-8ef9-46fa-9723-015fb17e7967

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_TauCentralScalar
import Definitions.hex_65.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_GrpNorm
import Definitions.hex_cb.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_DvTransferIdxOf
import Definitions.hex_46.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_MemOOfIsIntegral
import Theorems.hex_d8.hex_ee.Thm_PI_Dv_TIW_eps_eq
import Theorems.hex_c4.hex_57.Thm_PI_Dv_TIW_card_H_pos
import Theorems.hex_b3.hex_2e.Thm_PI_Dv_TIW_epsS_mul_epsS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.TIW
open PI.Dv NumberField
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
namespace PI.Dv.TIW
theorem _root_.solution (P : Pair K G) : eps P * eps P = eps P := by
  rw [eps_eq, smul_mul_smul_comm, epsS_mul_epsS, smul_smul]
  have : ((Nat.card P.H : ℕ) : K) ≠ 0 := by exact_mod_cast (card_H_pos P).ne'
  congr 1
  field_simp
end PI.Dv.TIW
