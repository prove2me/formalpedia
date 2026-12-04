-- Prove2me | solution 1 for Formalism.L2.Col.ocbPhi_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:42.531843+00:00
-- url     : https://prove2.me/submissions/bafdb952-78d2-4f07-a65f-3ac08e17af84

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {k₀ m t j n' c n : ℕ} (hr : ocbRanks k₀ m t j n' c n) :
    k₀ ≤ n' ∧ k₀ ≤ n ∧ k₀ + m - 1 + (j - 1) * t ≤ n + c ∧ k₀ + m - 1 + (j - 1) * t = n' + (c + 1) ∧ 1 ≤ k₀ ∧ 4 ≤ m := by
  obtain ⟨h1, -, h4, hj, hjm, hc, hn', hn⟩ := hr
  have hjt : (j - 1) * t ≤ j * t := Nat.mul_le_mul_right t (Nat.sub_le j 1)
  refine ⟨by omega, by omega, by omega, by omega, h1, h4⟩
end Formalism.L2.Col
