-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.chi_ev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:27.065297+00:00
-- url     : https://prove2.me/submissions/57bbac61-dc60-4f86-a9f9-52d51d6d61a5

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_0d.hex_f9.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ev_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (ts : List (Deg k × R)) : ∀ (F : GMod B R k),
    (∀ᶠ m in atTop, F.gr m = ⊥) → ∀ᶠ m in atTop, chi ts F m = 0 := by
  induction ts with
  | nil =>
    intro F h
    filter_upwards [h] with m hm
    show ((Module.length B (F.gr m)).toNat : ℤ) = 0
    rw [hm]
    simp
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F h
    have h1 : ∀ᶠ m in atTop, (F.quot s).gr m = ⊥ := by
      filter_upwards [h] with m hm
      show (F.gr m).map _ = ⊥
      rw [hm, Submodule.map_bot]
    have h2 : ∀ᶠ m in atTop, (F.ann s d).gr m = ⊥ := by
      filter_upwards [ev_shift d h] with m hm
      show (F.gr (m - d)).comap _ = ⊥
      rw [hm]
      exact LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _)
    filter_upwards [ih _ h1, ih _ h2] with m a b
    simp [chi, a, b]
end Formalism.MainNotions.V.Pf.V2.Calc.E4
