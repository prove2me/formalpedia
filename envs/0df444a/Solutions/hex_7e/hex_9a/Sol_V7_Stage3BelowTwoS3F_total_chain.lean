-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.total_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:43:57.187964+00:00
-- url     : https://prove2.me/submissions/cd1a80d2-0e53-4e53-bfc1-2b80e6049996

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Theorems.hex_86.hex_9f.Thm_V7_Stage3BelowTwoS3F_chainChecks_append
import Theorems.hex_f6.hex_13.Thm_V7_Stage3BelowTwoS3F_phaseOneTrace_lastD
import Theorems.hex_09.hex_9f.Thm_V7_Stage3BelowTwoS3F_phaseOne_chain
import Theorems.hex_7f.hex_b9.Thm_V7_Stage3BelowTwoS3F_phaseTwo_chain
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₁ m₂ : ℕ) (hm₁ : m₁ = horizon p eps M D) :
    chainChecks (phaseOneObs p eps M D x0 oracle 0)
      (phaseOneNewTrace p eps M D x0 oracle m₁ ++
        phaseTwoNewTrace p eps M D x0 oracle m₂) =
      allChecks p eps M D x0 oracle m₁ m₂ := by
  rw [chainChecks_append, phaseOneTrace_lastD, phaseOne_chain]
  subst m₁
  rw [← phaseTwoObs_zero, phaseTwo_chain]
  rfl
end V7.Stage3BelowTwoS3F
