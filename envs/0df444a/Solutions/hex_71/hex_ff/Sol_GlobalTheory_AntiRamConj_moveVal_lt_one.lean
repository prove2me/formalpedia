-- Prove2me | solution 1 for GlobalTheory.AntiRamConj.moveVal_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:34:10.125891+00:00
-- url     : https://prove2.me/submissions/ae37a5cb-8122-495a-b179-4e9499e07fdf

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiRamConj
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.AntiRamConj
theorem _root_.solution (c : Ω ≃+* Ω) (B : ValuationSubring Ω) (y : Ω) :
    (moveVal c B).valuation y < 1 ↔ B.valuation (c.symm y) < 1 := by
  rw [valuation_lt_one_iff', valuation_lt_one_iff', mem_moveVal, mem_moveVal, map_inv₀,
    map_eq_zero_iff _ c.symm.injective]
end GlobalTheory.AntiRamConj
