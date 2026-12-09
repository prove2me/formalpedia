-- Prove2me | solution 1 for RamanujanPetersson.EtPD2A.absTrace_bijective_of_open
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:57:27.162878+00:00
-- url     : https://prove2.me/submissions/315dbe25-3fcf-4b2c-b3c6-d3ab65c7c7f6

import Mathlib
import Definitions.hex_b9.hex_c0.Def_RPLib_FX_EtPD2A_014
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPD2A

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
    (s : GeomPt S) [IsIso (s.pt ≫ gS)] [Nonempty (cptXs (openCpt (A1.cptOver K gS) ι) s)] :
    Function.Bijective (trAbs K Λ p l hl m hΛ gS ι s) := by
  exact trAbs_bijective K Λ p l hl m hΛ gS ι s
