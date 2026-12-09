-- Prove2me | solution 1 for RamanujanPetersson.EtH2C.nonempty_hc_two_affineLine_linearEquiv_coinvariants
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:59:38.446857+00:00
-- url     : https://prove2.me/submissions/6411ea99-e4cb-4bba-a643-7c0090cab114

import Mathlib
import Definitions.hex_cb.hex_30.Def_RPLib_FX_EtH2C_077
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPi1Geo
  RamanujanPetersson.Places CurveCoh RamanujanPetersson.EtH2C

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
    [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra (Polynomial k) FK]
    [IsFractionRing (Polynomial k) FK] {Λ : Type} [CommRing Λ] [Finite Λ]
    (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G (GenBr.genPt (Polynomial k))))
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρG : EssSurj.fibRep (Polynomial k) FK G hG = ρ.comp (phiG p Fq k FK))
    (l m : ℕ) (hl : l.Prime) (hlp : l ≠ p) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Nonempty ((A1.cpt k).Hc Λ Set.univ G 2 ≃ₗ[Λ]
      Representation.Coinvariants (EssSurj.fibRep (Polynomial k) FK G hG)) := by
  exact ⟨H2cCoinv p Fq k FK G hG ρ hρ hρG hl hlp hm hΛ⟩
