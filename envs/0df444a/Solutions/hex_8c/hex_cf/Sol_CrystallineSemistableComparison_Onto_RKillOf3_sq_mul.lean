-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.sq_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:35.886047+00:00
-- url     : https://prove2.me/submissions/c002fce2-e180-4e73-8483-2b818539eb3f

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_63.hex_0a.Thm_CrystallineSemistableComparison_Onto_RKillOf3_sq_mk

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
    (hb' : m.Le b' e') (ha'' : m.Le a'' c'') (hb'' : m.Le b'' e'') (T : C') (x : sqM a b (m.G.obj T))
    (y : sqM a' b' (m.G.obj T)) :
    (m.sq ha'' hb'').τ T (h.mul x y) = h'.mul ((m.sq ha hb).τ T x) ((m.sq ha' hb').τ T y) := by
  obtain ⟨x, hx, rfl⟩ := sq_surj _ _ x
  obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
  rw [h.mul_mk, sq_mk, sq_mk, sq_mk, h'.mul_mk]
  exact (sq_eq _ _ _ _).2 (by rw [map_mul, sub_self]; exact zero_mem _)
