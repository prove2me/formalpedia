-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FormFamilies.ringHom_aevalZ
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:03:54.541911+00:00
-- url     : https://prove2.me/submissions/c2c15d50-be91-4b06-afc7-38ba0a3cb676

import Mathlib
set_option autoImplicit false
open MvPolynomial

theorem solution {σ A A' : Type*} [CommRing A] [CommRing A']
    [Algebra ℤ A] [Algebra ℤ A'] (f : A →+* A')
    (z : σ → A) (g : MvPolynomial σ ℤ) :
    f (aeval z g) = aeval (fun p => f (z p)) g := by
  have hcoeff : f.comp (algebraMap ℤ A) = algebraMap ℤ A' := Subsingleton.elim _ _
  simpa only [MvPolynomial.aeval_eq_eval₂Hom, hcoeff] using MvPolynomial.map_aeval z f g
