-- Prove2me | solution 1 for PositivityTheory.Xgp.c_algsq.LC.map_aeval_int
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:00.467161+00:00
-- url     : https://prove2.me/submissions/85c1fca2-9b19-4889-8536-731e4222af46

import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

open MvPolynomial

theorem solution {σ S T : Type} [CommRing S] [CommRing T]
    {_ : Algebra ℤ S} {_ : Algebra ℤ T}
    (θ : S →+* T) (w : σ → S) (f : MvPolynomial σ ℤ) :
    θ (aeval w f) = aeval (fun q => θ (w q)) f := by
  let θ' : S →ₐ[ℤ] T := { θ with commutes' := by intro z; simp }
  exact MvPolynomial.comp_aeval_apply w θ' f

