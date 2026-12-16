-- Prove2me | solution 1 for RamanujanPetersson.EtCupB.cupPairing_affineLine_perfect
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T13:32:30.622316+00:00
-- url     : https://prove2.me/submissions/a3741ff8-f6c8-45c2-add6-83f3d2f1405c

import Mathlib
import Definitions.hex_74.hex_1d.Def_RPLib_FX_EtCupB_026
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA
  RamanujanPetersson.EtCupB

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
    [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ]
    (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
    (M : EtSh Λ (A1 K)) (hM : IsLisseProj Λ M) (hW : RamanujanPetersson.EtH2W.WInf K M) (r r' : ℕ)
    (hB : Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ M 1)))
    (hB' : Nonempty (Module.Basis (Fin r') Λ ((A1.cpt K).Hc Λ Set.univ (dualSh M) 1))) :
    ∃ (hV : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M))
      (hR : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)) (hD : FreeClosedStalks Λ (dualSh M)),
      ∀ y : ↥(Spec (CommRingCat.of K)),
        Function.Bijective (cPair (geomPtAt y) (cupAbs K Λ p l hl m hΛ M hV hR hD)) := by
  classical
  exact ⟨van_abs K Λ p l hl m hΛ Fq hM.isLisse hW, free_abs K Λ p l hl m hΛ M 1 r hB, freeClosed_of_proj hM.dual,
    bijective_cPair_cupAbs p Fq K Λ l hl hlp m hm hΛ hM hW r r' hB hB' _ _ _⟩
