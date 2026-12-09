-- Prove2me | solution 1 for RamanujanPetersson.EtFinite.isLisse_of_hcZero_lines
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:22:50.560613+00:00
-- url     : https://prove2.me/submissions/201ff008-e315-4aaf-8f3a-ea4ea5022ed5

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite

theorem solution
    {K : Type} [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] [Finite Λ] {n : ℕ} (hn : 0 < n)
    (G : EtSh Λ (AnP K n))
    (h : ∀ z d : Fin n → K, d ≠ 0 → HcZero (A1.cpt K) ((pull (line K n z d) Λ).obj G)) (N : ℕ)
    (hfree : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) →
      Module.Free Λ (((geomPtAt y).stalkF Λ).obj G) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj G))
    (hc : ∀ y : AnP K n, IsClosed ({y} : Set (AnP K n)) →
      Nat.card (((geomPtAt y).stalkF Λ).obj G) = N) :
    IsLisse Λ G := by
  exact isLisse_of_lines hn G h N hfree hc
