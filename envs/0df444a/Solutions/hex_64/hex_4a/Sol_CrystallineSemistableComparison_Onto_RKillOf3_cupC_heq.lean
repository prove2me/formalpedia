-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.cupC_heq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:37:40.77008+00:00
-- url     : https://prove2.me/submissions/6e3b7f64-1f03-4ff0-b465-f042f9e1b7c8

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RKillOf3
open Pb HT CH
universe u v w
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
  (P : Pairing F₁ F₂ F₃)
theorem solution {p q n n' : ℕ} (e : n = n') (h : p + q = n) (h' : p + q = n') (f : Cn F₁ p) (g : Cn F₂ q) :
    HEq (P.cupC h f g) (P.cupC h' f g) := by
  subst e; rfl
