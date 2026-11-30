-- Prove2me | solution 1 for PositivityTheory.Mirab.Dim.eq_at_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:03:16.205328+00:00
-- url     : https://prove2.me/submissions/a379e709-b41e-404e-90ff-9a1329ba63f3

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_5e.hex_97.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndDim
import Theorems.hex_22.hex_9a.Thm_GlobalTheory_FiniteGL_mem_mirabInducedSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.FiniteGL Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Dim
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
variable (ψ₀ : AddChar k ℂ)
namespace PositivityTheory.Mirab.Dim
theorem _root_.solution (f : MirabInducedSpace n ψ₀) (x : mirabSub k n) :
    (f : mirabSub k n → ℂ) x =
      genericChar n ψ₀ ⟨_, rep_mem n x⟩ * (f : mirabSub k n → ℂ) (rep n x) := by
  have h := (mem_mirabInducedSpace n ψ₀ f).1 f.2 ⟨_, rep_mem n x⟩ (rep n x)
  have e : ((⟨_, rep_mem n x⟩ : uniSub k n) : mirabSub k n) * rep n x = x := inv_mul_cancel_right x (rep n x)
  rw [← h, e]
end PositivityTheory.Mirab.Dim
