-- Prove2me | solution 1 for GlobalTheory.ExtAtProof.injective_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:37.672005+00:00
-- url     : https://prove2.me/submissions/46fcd336-c5d2-4388-9548-d901b39befff

import Mathlib

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace

theorem solution {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    (φ : A →+* R) (hφ : φ.Flat) [IsLocalHom φ] : Function.Injective φ := by
  algebraize [φ]
  have : IsLocalHom (algebraMap A R) := ‹IsLocalHom φ›
  have : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A R
