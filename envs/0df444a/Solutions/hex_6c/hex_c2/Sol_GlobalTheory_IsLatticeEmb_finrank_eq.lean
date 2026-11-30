-- Prove2me | solution 1 for GlobalTheory.IsLatticeEmb.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:31:02.360178+00:00
-- url     : https://prove2.me/submissions/8bb7cf38-43e7-40d0-a49d-33467dfe421c

import Mathlib
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_Imports
import Definitions.hex_18.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_ExistsZsmulMemOfIsLattice
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_IsLatticeEmb_isBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open NumberField Matrix
open ReciprocityTheory.MultiplicativeHeights (IsLattice)
open scoped TensorProduct nonZeroDivisors
variable {r : ℕ}
variable {K : Type} [Field K] [NumberField K]
variable {M M' : Type} [AddCommGroup M] [Module (𝓞 K) M] [AddCommGroup M'] [Module (𝓞 K) M']
open GlobalTheory.IsLatticeEmb
variable {φ : M →ₗ[𝓞 K] (Fin r → K)}
namespace GlobalTheory.IsLatticeEmb
theorem _root_.solution (h : IsLatticeEmb φ) : Module.finrank (𝓞 K) M = r := by
  rw [← h.isBaseChange.finrank_eq, Module.finrank_fin_fun]
end GlobalTheory.IsLatticeEmb
