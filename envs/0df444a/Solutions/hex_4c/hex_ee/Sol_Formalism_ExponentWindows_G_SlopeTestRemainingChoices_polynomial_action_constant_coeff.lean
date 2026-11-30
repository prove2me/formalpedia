-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_constant_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:05:03.353613+00:00
-- url     : https://prove2.me/submissions/464bf9b4-c9fe-4865-9baf-2fa2eda4baec

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_3a.hex_9b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_pow
import Theorems.hex_a4.hex_63.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_projectionPoly_of_pow_eq_one
import Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct
import Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
import Theorems.hex_59.hex_88.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s E : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) (hE : s ≤ E) (JS : Finset ℤ)
    (f : Amb LL Ks D) :
    cf (Lev.pAct (PPoly Lev.u ℓ E JS) f) 0 =
      (∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) •
        (∑ k ∈ Finset.range (ℓ ^ E), (tD D Lev.σ ^ k) (cf f 0)) := by
  rw [cf_pAct, Ti_zero]
  exact aeval_projectionPoly_of_pow_eq_one (tD D Lev.σ) Lev.u ℓ E JS
    (tD_pow Lev.σ (ℓ ^ E) (iter_of_le Lev.σ ℓ s E h1.1 hE)) (cf f 0)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
