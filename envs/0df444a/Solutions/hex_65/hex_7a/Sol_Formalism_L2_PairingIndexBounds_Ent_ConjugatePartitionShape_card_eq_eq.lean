-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.card_eq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:45:02.593604+00:00
-- url     : https://prove2.me/submissions/6ccb41b9-4248-437a-a436-bab716b6087a

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Theorems.hex_5c.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_card_ge_eq
import Theorems.hex_ef.hex_53.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_card_eq_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
open Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
namespace Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
theorem _root_.solution {n K K' : ℕ} (sz : Fin K → ℕ) (sz' : Fin K' → ℕ) (hsz : ∀ k, sz k ≤ n) (hsz' : ∀ k, sz' k ≤ n)
    (h : (shapeDeg sz : Fin n → ℕ) = shapeDeg sz') (l : ℕ) (hl : 0 < l) :
    Fintype.card {k' // sz' k' = l} = Fintype.card {k // sz k = l} := by
  rw [Fintype.card_subtype, Fintype.card_subtype, card_eq_sub, card_eq_sub,
    card_ge_eq sz sz' hsz hsz' h l hl, card_ge_eq sz sz' hsz hsz' h (l + 1) (Nat.succ_pos l)]
end Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
