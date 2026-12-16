-- Prove2me | solution 1 for RamanujanPetersson.SpaceFillA.exists_frobenius_eq_of_mem_map_pi1geo
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:02:02.49958+00:00
-- url     : https://prove2.me/submissions/4271b6ed-d51e-4785-9c47-cb05ef655da0

import Mathlib
import Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB RamanujanPetersson.SpaceFillA

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (G : Type) [Group G]
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (FractionRing Fq[X][X])))) :
    ∃ r₀ N : ℕ, 0 < N ∧ ∀ r : ℕ, r₀ ≤ r → N ∣ r →
      ∀ g ∈ (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ,
        ∃ (u : Fq[X][X] →+* Ω) (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+* Ω)
          (F : Pi1 Fq[X][X] (FractionRing Fq[X][X])),
          (∀ a : Fq[X][X], u a ^ (Fintype.card Fq ^ r) = u a) ∧
          (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) = u a) ∧
          (∀ b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X],
            w (F • b) = w b ^ (Fintype.card Fq ^ r)) ∧
          ρ F = g := by
  obtain ⟨n, -, hq⟩ := FiniteField.card Fq p
  obtain ⟨r0, N, hN, h⟩ :=
    RamanujanPetersson.SpaceFillA.chebA2 (Fq := Fq) n.pos (FrobFam.ofCharP Ω p) ρ hρ
  refine ⟨r0, N, hN, fun r hr hNr g hg => ?_⟩
  have h1 := h r hr hNr
  unfold ChebAt at h1
  rw [RamanujanPetersson.Lefschetz.pi1geo_pow Fq[X][X] (FractionRing Fq[X][X]) p n.pos] at h1
  obtain ⟨u, F, hu, ⟨w, hwu, hwF⟩, hF⟩ := h1 g hg
  have hp : p ^ ((n : ℕ) * r) = Fintype.card Fq ^ r := by rw [hq, pow_mul]
  refine ⟨u, w, F, fun a => ?_, fun a => by rw [← hwu]; rfl, fun b => ?_, hF⟩
  · rw [← hp, ← FrobFam.fr_apply (FrobFam.ofCharP Ω p)]; exact hu a
  · rw [← hp, ← FrobFam.fr_apply (FrobFam.ofCharP Ω p)]; exact hwF b
