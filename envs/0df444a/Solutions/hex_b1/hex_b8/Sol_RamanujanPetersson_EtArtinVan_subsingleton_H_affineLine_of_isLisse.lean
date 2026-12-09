-- Prove2me | solution 1 for RamanujanPetersson.EtArtinVan.subsingleton_H_affineLine_of_isLisse
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:35:49.765387+00:00
-- url     : https://prove2.me/submissions/f9d5bf94-ad31-4c22-afdc-3dd3a0b5f36a

import Mathlib
import Definitions.hex_15.hex_7a.Def_RPLib_FX_EtArtinVan_029
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArtinVan

theorem solution
    (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (G : EtSh Λ (Spec (CommRingCat.of (Polynomial k)))) (hG : IsLisse Λ G) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (H Λ G n) := by
  exact ⟨fun a b => (Lisse.H_eq_zero_of_lisse Fp k l hl m hΛ G hG n hn a).trans
    (Lisse.H_eq_zero_of_lisse Fp k l hl m hΛ G hG n hn b).symm⟩
