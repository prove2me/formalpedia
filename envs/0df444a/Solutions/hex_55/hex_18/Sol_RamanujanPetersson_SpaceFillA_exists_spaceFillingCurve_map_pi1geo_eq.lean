-- Prove2me | solution 1 for RamanujanPetersson.SpaceFillA.exists_spaceFillingCurve_map_pi1geo_eq
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:21:23.877118+00:00
-- url     : https://prove2.me/submissions/85ba0718-ada7-4663-ada1-689e60649f69

import Mathlib
import Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB RamanujanPetersson.SpaceFillA

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
    (G : Type) [Group G] [Finite G]
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* G)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (FractionRing Fq[X][X])))) :
    ∃ r₀ N : ℕ, 0 < N ∧ ∀ r : ℕ, r₀ ≤ r → N ∣ r →
      ∃ (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+*
          proChart (BCn Fq r) (LCn Fq r) (BCn Fq r))
        (i : Pi1 (BCn Fq r) (LCn Fq r) →* Pi1 Fq[X][X] (FractionRing Fq[X][X])),
        (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) =
          Algebra.ofId (BCn Fq r) _ (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) a)) ∧
        (∀ (σ : Pi1 (BCn Fq r) (LCn Fq r)) (b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X]),
          w (i σ • b) = σ • w b) ∧
        (pi1geo (BCn Fq r) (LCn Fq r) p).map (ρ.comp i) =
          (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ := by
  obtain ⟨n, -, hq⟩ := FiniteField.card Fq p
  obtain ⟨r0, N, hN, h⟩ :=
    RamanujanPetersson.SpaceFillA.spaceFill_geo_eq_closure p (Fq := Fq) n.pos hq ρ hρ
  refine ⟨r0 + 1, N, hN, fun r hr hNr => ?_⟩
  have hr0 : 0 < r := by omega
  have h1 := h r hr0 (by omega) hNr
  rw [RamanujanPetersson.Lefschetz.pi1geo_pow (BCn Fq r) (LCn Fq r) p n.pos,
    RamanujanPetersson.Lefschetz.pi1geo_pow Fq[X][X] (FractionRing Fq[X][X]) p n.pos] at h1
  exact ⟨wC Fq hr0, RamanujanPetersson.EtArithB3.iStar (wC Fq hr0) (hwC Fq hr0), hwC Fq hr0,
    RamanujanPetersson.EtArithB3.iStar_spec (wC Fq hr0) (hwC Fq hr0), h1⟩
