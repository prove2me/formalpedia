-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.sq_mk
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:40:58.89971+00:00
-- url     : https://prove2.me/submissions/8e1cddcb-98c9-4e44-beed-33c7f4285d63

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
variable {R R' : Type} [CommRing R] [CommRing R'] {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'}
theorem solution (m : SMor Φ Φ' σ) {a b : IdF Φ.A} {a' b' : IdF Φ'.A} (ha : m.Le a a') (hb : m.Le b b') (T : C')
    (x : Φ.A.obj (m.G.obj T)) (hx : x ∈ a.S _) :
    (m.sq ha hb).τ T (sqMk a b x hx) = sqMk a' b' (m.ρ T x) (ha T x hx) := by
  exact rfl
