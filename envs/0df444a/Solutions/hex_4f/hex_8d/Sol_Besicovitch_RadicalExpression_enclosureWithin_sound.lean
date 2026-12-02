-- Prove2me | solution 1 for Besicovitch.RadicalExpression.enclosureWithin_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:01.525095+00:00
-- url     : https://prove2.me/submissions/715d2f81-4240-46ee-809e-2e2b9b4f05fb

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Theorems.hex_fc.hex_07.Thm_Besicovitch_RadicalExpression_enclosure_sound
public import Theorems.hex_6a.hex_93.Thm_Besicovitch_RationalExpression_enclosure_sound


set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression
namespace Besicovitch.RadicalExpression
theorem _root_.solution {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ} (hx : ∀ i, (X i).Contains (x i))
    {target : RationalInterval} (h : f.enclosureWithin X target = some target) :
    target.Contains (f.eval x) := by
  unfold enclosureWithin at h
  cases hI : f.enclosure X with
  | none => simp [hI] at h
  | some I =>
      rw [hI] at h
      dsimp at h
      split at h
      · rename_i hsub
        have hvalue := enclosure_sound hx hI
        constructor
        · have hlower : (target.lower : ℝ) ≤ I.lower := by exact_mod_cast hsub.1
          exact hlower.trans hvalue.1
        · have hupper : (I.upper : ℝ) ≤ target.upper := by exact_mod_cast hsub.2
          exact hvalue.2.trans hupper
      · contradiction
end Besicovitch.RadicalExpression
