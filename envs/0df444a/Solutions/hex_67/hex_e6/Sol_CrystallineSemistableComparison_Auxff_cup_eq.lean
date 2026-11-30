-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.cup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:27:47.683706+00:00
-- url     : https://prove2.me/submissions/1ff47edb-6fbc-4d27-8b93-d5152d2bdfc7

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R}
    {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q n : ℕ} (h : p + q = n)
    (x : H F₁ p) (y : H F₂ q) : P.cup h x y = (toCx P).cup h x y := by
  unfold Pairing.cup CxPairing.cup
  split_ifs with hz
  · rfl
  · exact absurd ((toCx P).leib h _ _ |>.trans (by
      rw [show d F₁ p (Quotient.out x).1 = 0 from (Quotient.out x).2,
        show d F₂ q (Quotient.out y).1 = 0 from (Quotient.out y).2]; simp)) hz
end CrystallineSemistableComparison.Auxff
