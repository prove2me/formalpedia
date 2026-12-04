-- Prove2me | solution 1 for Formalism.L2.Col.nz_sX_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:53.317422+00:00
-- url     : https://prove2.me/submissions/6198a6b2-0ed9-40e7-a80a-d03c5579ca6a

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable (R : Ranks)
namespace Formalism.L2.Col
theorem _root_.solution (B : ℕ) : ∃ z : ℤ, sX R B = z := by
  obtain ⟨a, ha⟩ := R.k_even
  obtain ⟨c, hc⟩ := R.t_odd
  have hk := R.m_add_three_le_k
  have hn : ((R.N R.m - 1 : ℕ) : ℚ) = (R.k : ℚ) + (R.m : ℚ) * ((R.t : ℚ) + 1) - 1 := by
    have : R.N R.m - 1 + 1 = R.k + R.m * (R.t + 1) := by
      unfold Ranks.N
      omega
    have h2 : ((R.N R.m - 1 + 1 : ℕ) : ℚ) = ((R.k + R.m * (R.t + 1) : ℕ) : ℚ) := by rw [this]
    push_cast at h2
    linarith
  unfold sX
  rw [hn, ha, hc]
  exact ⟨(c : ℤ) - ((a : ℤ) + (R.m : ℤ) * ((c : ℤ) + 1) - 1) + ((a : ℤ) + a) + (B : ℤ) * (2 * (c : ℤ) + 1 + 1), by push_cast; ring⟩
end Formalism.L2.Col
