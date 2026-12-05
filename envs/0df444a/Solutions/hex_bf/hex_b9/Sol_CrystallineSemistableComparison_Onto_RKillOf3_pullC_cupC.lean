-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.pullC_cupC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:45.410608+00:00
-- url     : https://prove2.me/submissions/92c7d0cd-2dac-435f-8f12-7878bb4b478c

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_5e.hex_de.Thm_CrystallineSemistableComparison_Auxff_term_pull
import Theorems.hex_8c.hex_cf.Thm_CrystallineSemistableComparison_Onto_RKillOf3_sq_mul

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
theorem solution (m : SMor Φ Φ' σ) {a b a' b' a'' b'' : IdF Φ.A} {c e c' e' c'' e'' : IdF Φ'.A}
    (h : MulOk a b a' b' a'' b'') (h' : MulOk c e c' e' c'' e'') (ha : m.Le a c) (hb : m.Le b e) (ha' : m.Le a' c')
    (hb' : m.Le b' e') (ha'' : m.Le a'' c'') (hb'' : m.Le b'' e'') {p q n : ℕ} (g : p + q = n) (f : Cn (sq a b) p)
    (k : Cn (sq a' b') q) :
    (m.sq ha'' hb'').pullC n (h.pair.cupC g f k) =
      h'.pair.cupC g ((m.sq ha hb).pullC p f) ((m.sq ha' hb').pullC q k) := by
  funext s
  show (m.sq ha'' hb'').τ _ (h.mul _ _) = h'.mul _ _
  rw [sq_mul m h h' ha hb ha' hb' ha'' hb'']
  exact congrArg₂ (fun x y => h'.mul x y) (CrystallineSemistableComparison.Auxff.term_pull (m.sq ha hb) s f _ _)
    (CrystallineSemistableComparison.Auxff.term_pull (m.sq ha' hb') s k _ _)
