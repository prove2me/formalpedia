-- Prove2me | solution 2 for CrystallineSemistableComparison.Onto.RKillOf3.pullC_cupC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:11.286507+00:00
-- url     : https://prove2.me/submissions/ac2cca5f-6438-4579-a796-61fc03fc3ba8

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_8c.hex_cf.Thm_CrystallineSemistableComparison_Onto_RKillOf3_sq_mul
import Theorems.hex_5e.hex_de.Thm_CrystallineSemistableComparison_Auxff_term_pull
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
namespace CrystallineSemistableComparison.Onto.RKillOf3
theorem _root_.solution (m : SMor Φ Φ' σ) {a b a' b' a'' b'' : IdF Φ.A} {c e c' e' c'' e'' : IdF Φ'.A}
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
end CrystallineSemistableComparison.Onto.RKillOf3
