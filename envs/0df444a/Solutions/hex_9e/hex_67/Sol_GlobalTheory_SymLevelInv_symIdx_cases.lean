-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.symIdx_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:08.173439+00:00
-- url     : https://prove2.me/submissions/86c7a438-2a3a-45c9-b306-ee8191b5261e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.SymLevelInv
theorem _root_.solution (k rS i : ℕ) : (i < k ∧ symIdx k rS i = i + rS) ∨
    (k ≤ i ∧ i < k + rS ∧ symIdx k rS i = i - k) ∨ (k + rS ≤ i ∧ symIdx k rS i = i) := by
  unfold symIdx; split_ifs <;> omega
end GlobalTheory.SymLevelInv
