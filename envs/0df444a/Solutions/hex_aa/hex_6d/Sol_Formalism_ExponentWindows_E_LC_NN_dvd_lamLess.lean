-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.NN_dvd_lamLess
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:03:07.40584+00:00
-- url     : https://prove2.me/submissions/8eff6e92-0ed3-41b0-8751-fbb393820680

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_c9.hex_5c.Thm_Formalism_ExponentWindows_E_LC_lam_dvd
import Theorems.hex_6c.hex_03.Thm_Formalism_ExponentWindows_E_LC_lamLess_eq
import Theorems.hex_4f.hex_ea.Thm_Formalism_ExponentWindows_E_LC_levelCond_dvd_sub
import Theorems.hex_df.hex_69.Thm_Formalism_ExponentWindows_E_LC_levelCond_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) {ℓ ell : ℕ} {p : ℕ → PowerSeries O}
    (hp : DistinguishedFamily ϖ ℓ ell p) (H b : ℕ → ℕ) (kind : ℕ → Kind) (V : ℕ → Submodule O (Fin r → O))
    (y : Fin r → PowerSeries O) (hy : NN ϖ p H b kind V ell y) (s₁ : ℕ) (hs₁ : s₁ < ell)
    (honly : ∀ s < ell, s ≠ s₁ → kind s ≠ Kind.up) (g : (Fin r → O) →ₗ[O] O) :
    LamLess p H ell s₁ (b s₁) ∣ linExt g y := by
  rw [lamLess_eq p H ell s₁ (b s₁) hs₁]
  apply lam_dvd ϖ hϖ hp
  intro s hs
  by_cases h1 : s = s₁
  · subst h1
    rw [Function.update_self]
    exact levelCond_dvd_sub ϖ hϖ (hp.1 s hs) _ _ _ _ y (hy s hs) g
  · rw [Function.update_of_ne h1]
    exact levelCond_dvd ϖ hϖ (hp.1 s hs) _ _ _ _ y (hy s hs) g
      (fun hk => absurd hk (honly s hs h1))
end Formalism.ExponentWindows.E.LC
