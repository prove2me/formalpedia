-- Prove2me | solution 1 for UpperTheory.N.Cyc.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:53.751988+00:00
-- url     : https://prove2.me/submissions/d9ec3ac9-aa38-4ce0-9551-da8c897a56f7

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.Cyc
theorem _root_.solution {M : ℕ} (hM : 0 < M) (S : IntermediateField ℚ_[l] (Om l)) (hS : ∀ x : Om l, x ^ M = 1 → x ∈ S)
    (σ : Om l →ₐ[ℚ_[l]] Om l) (x : Om l) (hx : x ∈ (Kc l M hM).1) : σ x ∈ S := by
  have key : (Kc l M hM).1 ≤ S.comap σ := IntermediateField.adjoin_le_iff.2 fun y hy => by
    refine hS _ ?_
    have hy' : y ^ M = 1 := hy
    rw [← map_pow, hy', map_one]
  exact key hx
end UpperTheory.N.Cyc
