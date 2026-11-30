-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:22:23.699895+00:00
-- url     : https://prove2.me/submissions/27248e06-72fb-45e2-abdb-6c6dfc7da374

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution {a b : ℕ} (hab : b < a) (f : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ)) : ∃ c, c ≠ 0 ∧ f c = 0 := by
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using hab)
  obtain ⟨c, hc, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨c, h0, hc⟩
end GlobalTheory.LatSplitPrime
