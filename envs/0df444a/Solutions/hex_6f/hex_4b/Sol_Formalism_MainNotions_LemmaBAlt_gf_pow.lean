-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.gf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:45.243151+00:00
-- url     : https://prove2.me/submissions/5d9d1dfb-61c5-42af-b1a1-e3ff1a3d39f1

import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (hf : f ≠ 0) (x : GaloisField p f) (t : ℕ) : x ^ (p ^ (f * t)) = x := by
  let _ : Fintype (GaloisField p f) := Fintype.ofFinite _
  rw [pow_mul, ← GaloisField.card p f hf, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
end Formalism.MainNotions.LemmaBAlt
