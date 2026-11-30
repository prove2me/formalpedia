-- Prove2me | solution 1 for GlobalTheory.T.lattice_glue_over_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:07.350521+00:00
-- url     : https://prove2.me/submissions/f8bd6707-32ef-4779-a7fc-1a6fd5a0489c

import Mathlib
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_81.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimesStatement
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_lat_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] [CharZero Ω] [IsLocallyNoetherian X] (S : Finset ℕ) (L₀ : Lat ξ E) (Lp : ℕ → Lat ξ E) (r : ℕ) (V : Submodule Ω E), IsCptGen ξ → (∀ l ∈ S, l.Prime) → L₀.IsVBOn {q | ∀ l ∈ S, ¬ InFibre ξ l q} r V → (∀ l ∈ S, (Lp l).IsVBOn {q | ∀ l' : ℕ, l'.Prime → l' ≠ l → ¬ InFibre ξ l' q} r V) → (∀ l ∈ S, ∀ q : Cpt ξ, (∀ l' : ℕ, l'.Prime → ¬ InFibre ξ l' q) → Lp l q = L₀ q) → ∃ L : Lat ξ E, L.IsVB r V ∧ (∀ q : Cpt ξ, (∀ l ∈ S, ¬ InFibre ξ l q) → L q = L₀ q) ∧ ∀ l ∈ S, ∀ q : Cpt ξ, InFibre ξ l q → L q = Lp l q := by
  first | exact @GlobalTheory.CompanionTheory.Ar.lat_glue | exact GlobalTheory.CompanionTheory.Ar.lat_glue | (intros; apply GlobalTheory.CompanionTheory.Ar.lat_glue <;> assumption)
end _root_.GlobalTheory.T
