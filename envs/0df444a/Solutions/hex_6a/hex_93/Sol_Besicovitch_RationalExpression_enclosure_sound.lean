-- Prove2me | solution 1 for Besicovitch.RationalExpression.enclosure_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:32.053848+00:00
-- url     : https://prove2.me/submissions/dd88ff03-35bb-4a31-9859-6738a8d5caa4

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Theorems.hex_67.hex_90.Thm_Besicovitch_RationalInterval_singleton_contains
public import Theorems.hex_2f.hex_4d.Thm_Besicovitch_RationalInterval_add_contains
public import Theorems.hex_f3.hex_e0.Thm_Besicovitch_RationalInterval_neg_contains
public import Theorems.hex_17.hex_c3.Thm_Besicovitch_RationalInterval_mul_contains
public import Theorems.hex_d7.hex_1e.Thm_Besicovitch_RationalInterval_inv_contains

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalExpression
namespace Besicovitch.RationalExpression
theorem _root_.solution {n : ℕ} {f : RationalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ}
    (hx : ∀ i, (X i).Contains (x i)) {I : RationalInterval} (hI : f.enclosure X = some I) :
    I.Contains (f.eval x) := by
  induction f generalizing I with
  | var i =>
      simp only [enclosure, Option.some.injEq] at hI
      subst I
      exact hx i
  | constant q =>
      simp only [enclosure, Option.some.injEq] at hI
      subst I
      exact RationalInterval.singleton_contains q
  | add f g hf hg =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          cases hgI : g.enclosure X with
          | none => simp [hfI, hgI] at hI
          | some Ig =>
              simp [hfI, hgI] at hI
              subst I
              exact RationalInterval.add_contains (hf hfI) (hg hgI)
  | neg f hf =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          simp [hfI] at hI
          subst I
          exact RationalInterval.neg_contains (hf hfI)
  | mul f g hf hg =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          cases hgI : g.enclosure X with
          | none => simp [hfI, hgI] at hI
          | some Ig =>
              simp [hfI, hgI] at hI
              subst I
              exact RationalInterval.mul_contains (hf hfI) (hg hgI)
  | inv f hf =>
      simp only [enclosure] at hI
      cases hfI : f.enclosure X with
      | none => simp [hfI] at hI
      | some If =>
          rw [hfI] at hI
          dsimp at hI
          split at hI
          · rename_i h
            simp only [Option.some.injEq] at hI
            subst I
            exact RationalInterval.inv_contains (hf hfI) h
          · contradiction
end Besicovitch.RationalExpression
