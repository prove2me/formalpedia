-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.kerProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:13.184278+00:00
-- url     : https://prove2.me/submissions/c307cdfa-a81a-468b-aebd-5d4beec10c3f

import Mathlib
import Definitions.hex_dc.hex_5e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerIdeal
import Definitions.hex_24.hex_7a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerProd
import Theorems.hex_1e.hex_6b.Thm_ReciprocityTheory_ChartRestriction_L1_kerProd_ideal
import Theorems.hex_3e.hex_22.Thm_ReciprocityTheory_ChartRestriction_L1_kerProd_prin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (d : ℕ) (L : PeriodPair) (hsq : Squarefree d) (hd4 : d % 4 = 3) (hCM : HasCMBy d L) (l : ℕ)
    (hl : l.Prime) (h5 : 5 ≤ l) (hld : ¬ l ∣ d) (e : ℕ) (he : e = 2 ∨ e = 3 ∧ d ≠ 3) :
    KerProdAt d L l e := by
  rcases he with he | ⟨he, hd3⟩
  · exact kerProd_prin d L hd4 hCM l hl h5 hld e (Or.inl he)
  · by_cases h3 : 3 ∣ d
    · subst he
      exact kerProd_ideal d L hsq hd4 hCM l hl h3 hd3
    · exact kerProd_prin d L hd4 hCM l hl h5 hld e (Or.inr ⟨he, h3⟩)
end ReciprocityTheory.ChartRestriction.L1
