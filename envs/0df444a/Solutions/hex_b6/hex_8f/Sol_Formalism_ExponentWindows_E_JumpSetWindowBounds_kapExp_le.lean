-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.kapExp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:58.744167+00:00
-- url     : https://prove2.me/submissions/318256e2-6f18-4d04-808a-f020d70bced5

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_5d.hex_ea.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_second_jump_set_in_windows
import Theorems.hex_e8.hex_db.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_kappa_of_kappa_bound
import Theorems.hex_bf.hex_7b.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_kap_mono
import Theorems.hex_49.hex_44.Thm_Formalism_ExponentWindows_E_kappa_exponent_in_window
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ℓ ell ellmax g G₀ Sz η hh kap a₀ : ℕ} {kind : ℕ → Kind} {b : ℕ → ℕ}
    (hp : ℓ.Prime) (hG : G₀ ≤ g) (hS : Sz ≤ g) (hη : η ≤ g) (hg : g ≤ hh)
    (hb : ∀ s < ell, kind s ≠ Kind.thin → b s + Sz ≤ hh) (hw : TextWord ℓ ell a₀ b kind)
    (hle : ell ≤ ellmax) (hk : kapOf ℓ (ellmax - 1) g hh ≤ (kap : ℝ)) :
    kapExp ℓ (ell - 1) (jumpWindows ell g kind b) ≤ kap ∧
      kapExp ℓ (ell - 1) (wideWindows ell g G₀ Sz η kind b) ≤ kap := by
  obtain ⟨⟨t₀, t₁, ht⟩, -⟩ := hw
  have hk' := kap_mono hle hk
  have hl : (0 : ℝ) ≤ ((ell - 1 : ℕ) : ℝ) + 1 + 1 / ((ℓ : ℝ) - 1) := by
    have : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hp.one_lt
    have : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    positivity
  have key : ∀ z : Fin 3 → ℕ, ∑ m, z m ≤ 7 * g → kapWin ℓ (ell - 1) 3 z (2 * hh) ≤ (kap : ℝ) := by
    intro z hz
    have hz' : (∑ m, (z m : ℝ)) ≤ 7 * (g : ℝ) := by exact_mod_cast hz
    have h1 := mul_le_mul_of_nonneg_left hz' hl
    unfold kapWin
    push_cast
    linarith
  constructor
  · have h2 := (kappa_exponent_in_window ℓ (ell - 1) _ 3 _ _ (2 * hh) hp (second_jump_set_in_windows hg hb ht)).trans
      (key _ (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega))
    exact_mod_cast h2
  · have h4 := (kappa_exponent_in_window ℓ (ell - 1) _ 3 _ _ (2 * hh) hp
      (kappa_of_kappa_bound hG hS hη hg hb ht)).trans
      (key _ (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega))
    exact_mod_cast h4
end Formalism.ExponentWindows.E.JumpSetWindowBounds
