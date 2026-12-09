-- Prove2me | solution 1 for RamanujanPetersson.EtArithC1.subsingleton_hc_zero_affineLine_and_puncturedLine
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T18:18:46.445636+00:00
-- url     : https://prove2.me/submissions/65337e37-3727-4712-a415-980ba2741eea

import Mathlib
import Definitions.hex_65.hex_6d.Def_RPLib_FX_EtArithC1_013
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPi1Punct

theorem solution :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]
        (G : EtSh Λ (Spec (CommRingCat.of k[X]))), IsLisse Λ G →
      Subsingleton ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ G 0)) ∧
    (∀ (k : Type) [Field k] (g : k[X]) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
        [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)] (Λ : Type) [CommRing Λ]
        (G : EtSh Λ (Spec (CommRingCat.of (AK K g)))), IsLisse Λ G →
      Subsingleton ((CurveHn.P1.cptOf (jA K (g.map (algebraMap k K)))).Hc Λ Set.univ G 0)) := by
  exact ⟨fun k _ _ Λ _ G hG => RamanujanPetersson.EtArithC1.hc_zero_A1 k hG,
    fun k _ g K _ _ _ _ _ _ Λ _ G hG => RamanujanPetersson.EtArithC1.hc_zero_U (g := g) K hG⟩
