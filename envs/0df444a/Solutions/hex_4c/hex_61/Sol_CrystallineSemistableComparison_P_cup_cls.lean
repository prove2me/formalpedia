-- Prove2me | solution 1 for CrystallineSemistableComparison.P.cup_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:47.485728+00:00
-- url     : https://prove2.me/submissions/c4fd3d99-5c6b-4079-b4aa-ccbfe6036782

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_f2.hex_49.Thm_CrystallineSemistableComparison_P_cxcup_cls
import Theorems.hex_67.hex_e6.Thm_CrystallineSemistableComparison_Auxff_cup_eq
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed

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
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R} {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q n : ℕ} (h : p + q = n) (a : Cn F₁ p) (b : Cn F₂ q) ha hb, ∃ hc, P.cup h ((cx F₁).cls a ha) ((cx F₂).cls b hb) = (cx F₃).cls (P.cupC h a b) hc := by
  intro R _ C _ F₁ F₂ F₃ P p q n h a b ha hb
  exact ⟨CrystallineSemistableComparison.Auxff.closed (CrystallineSemistableComparison.Auxff.toCx P) h a b ha hb,
    (CrystallineSemistableComparison.Auxff.cup_eq P h _ _).trans (CrystallineSemistableComparison.P.cxcup_cls (CrystallineSemistableComparison.Auxff.toCx P) h a b ha hb _)⟩
end CrystallineSemistableComparison.P
