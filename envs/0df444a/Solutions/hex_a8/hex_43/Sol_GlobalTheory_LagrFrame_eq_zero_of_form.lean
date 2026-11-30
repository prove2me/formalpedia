-- Prove2me | solution 1 for GlobalTheory.LagrFrame.eq_zero_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:18.173247+00:00
-- url     : https://prove2.me/submissions/fe0c68c4-d807-4e16-9cd6-6795df0cd7c9

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_b9.hex_cf.Thm_GlobalTheory_LagrFrame_form_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution (w : (κ → k) × (κ → k)) (h : ∀ v, form v w = 0) : w = 0 := by
  classical
  ext i
  · have := h (0, Pi.single i 1)
    rw [form_apply] at this
    simpa [dotProduct_single] using this
  · have := h (Pi.single i 1, 0)
    rw [form_apply] at this
    simpa [single_dotProduct] using this
end GlobalTheory.LagrFrame
