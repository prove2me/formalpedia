-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__Lam_244c3523d0a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:16.714448+00:00
-- url     : https://prove2.me/submissions/bd65584d-9494-482a-b47d-90cbeb85e6b3

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_02.hex_72.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025
import Theorems.hex_2c.hex_65.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (B : Base O) (h3 : B.E3) (h4 : B.E4) (H : ℕ → ℕ) (ell : ℕ) :
    ∃ a : PowerSeries O, B.γ (Formalism.ExponentWindows.abelian₂ B.p H ell) = Formalism.ExponentWindows.abelian₂ B.p H ell * (1 + X * a) := by
  simp only [Formalism.ExponentWindows.abelian₂]
  induction ell with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := γ_pow_one (γp B h3 h4 k) (H k)
    exact ⟨a + b + X * a * b, by rw [Finset.prod_range_succ, map_mul, ha, hb]; ring⟩
end Formalism.ExponentWindows.E.XDivisibilityOfActions
