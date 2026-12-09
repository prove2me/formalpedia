-- Prove2me | solution 1 for RamanujanPetersson.CurveCoh.curve_les_and_frob_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:00:58.445312+00:00
-- url     : https://prove2.me/submissions/b0e3c101-13f2-4918-a058-79123118c194

import Mathlib
import Definitions.hex_6d.hex_de.Def_RPLib_S4_CurveCohCurve
set_option autoImplicit false

open RamanujanPetersson RamanujanPetersson.CurveCoh

theorem solution
    (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)
    (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
    [IsScalarTower R0 K (maxUnram A K)] (S : Type) [Nonempty S] (D : BdryData A K q R0 S)
    (Λ : Type) [CommRing Λ] (M : Type) [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 A K) M)
    (ψ : Pi1 A K) (τ : S → S) (h : S → pi1geo A K q)
    (hτ : BdryCompat (pi1geo A K q) D.inertia ψ τ h) :
    (Function.Injective (h0ToBdry ρ (pi1geo A K q) D.inertia) ∧
      Function.Exact (h0ToBdry ρ (pi1geo A K q) D.inertia) (bdryToH1c ρ (pi1geo A K q) D.inertia) ∧
      Function.Exact (bdryToH1c ρ (pi1geo A K q) D.inertia) (h1cToH1 ρ (pi1geo A K q) D.inertia) ∧
      LinearMap.range (h1cToH1 ρ (pi1geo A K q) D.inertia) = H1par ρ (pi1geo A K q) D.inertia) ∧
    (∀ m : H0 ρ (pi1geo A K q),
      frobBdry ρ (pi1geo A K q) D.inertia ψ τ h hτ (h0ToBdry ρ (pi1geo A K q) D.inertia m) =
        h0ToBdry ρ (pi1geo A K q) D.inertia (frobH0 ρ (pi1geo A K q) ψ m)) ∧
    (∀ b : bdryInv ρ (pi1geo A K q) D.inertia,
      frobH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ (bdryToH1c ρ (pi1geo A K q) D.inertia b) =
        bdryToH1c ρ (pi1geo A K q) D.inertia (frobBdry ρ (pi1geo A K q) D.inertia ψ τ h hτ b)) ∧
    (∀ x : H1c ρ (pi1geo A K q) D.inertia,
      h1cToH1 ρ (pi1geo A K q) D.inertia (frobH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ x) =
        frobH1 ρ (pi1geo A K q) ψ (h1cToH1 ρ (pi1geo A K q) D.inertia x)) := by
  exact ⟨curve_les q ρ D, frobBdry_h0ToBdry ρ (pi1geo A K q) D.inertia ψ τ h hτ,
    frobH1c_bdryToH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ,
    h1cToH1_frobH1c ρ (pi1geo A K q) D.inertia ψ τ h hτ⟩
