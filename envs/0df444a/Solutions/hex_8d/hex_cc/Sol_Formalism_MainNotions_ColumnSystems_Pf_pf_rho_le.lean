-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pf_rho_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:23.725333+00:00
-- url     : https://prove2.me/submissions/e97bd7e9-99f6-48c0-9bf1-557b57b78876

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_34.hex_53.Thm_Formalism_MainNotions_ColumnSystems_Pf_strip_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [NeZero r] (h : IsChain (kLetters A Ai Ci) mu) (i : Fin s) :
    pairRho mu i.val ≤ mu ⟨2 * i.val + 1, by omega⟩ (0 : Fin r).succ + pairW mu i.val := by
  obtain ⟨hW, -, hw, -, -, -, -, -⟩ := pair_top h i
  have h1 := strip_first hW
  rw [Int.toNat_of_nonneg hw] at h1
  unfold pairRho
  rw [finPos_eq (2 * s + 1) (2 * i.val + 2) (by omega)]
  exact h1
end Formalism.MainNotions.ColumnSystems.Pf
