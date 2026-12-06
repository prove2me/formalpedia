-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CatPrism.hd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:25.057259+00:00
-- url     : https://prove2.me/submissions/06d6bfa1-8515-48e2-88f4-49f8fa8d1d0b

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_db.hex_8c.Thm_GlobalTheory_CompanionTheory_CatPrism_val_congr
import Theorems.hex_7a.hex_aa.Thm_GlobalTheory_CompanionTheory_CatPrism_val_d
import Theorems.hex_1e.hex_d5.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_tele
import Theorems.hex_61.hex_bd.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_diag
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_diag
import Theorems.hex_78.hex_98.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_first
import Theorems.hex_e3.hex_fa.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_first
import Theorems.hex_d2.hex_4d.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_last_comp_succAbove_zero
import Theorems.hex_ff.hex_11.Thm_GlobalTheory_CompanionTheory_CatPrism_predAbove_last_comp_succAbove_id
import Theorems.hex_18.hex_e9.Thm_GlobalTheory_CompanionTheory_CatPrism_val_top
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_CatPrism_val_bot
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_CompanionTheory_CatPieces_val_congr
import Theorems.hex_16.hex_34.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_congr
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
namespace GlobalTheory.CompanionTheory.CatPrism
theorem _root_.solution (m₁ : CH.Mor F F' σ) (α : m₁.G ⟶ m₂.G)
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x)
    (s : ComposableArrows C' n) (f : CH.Cn F n) :
    htpy m₂ α n (CH.d F n f) s = m₂.pullC n f s - m₁.pullC n f s +
      ∑ i : Fin (n + 1), ∑ l : Fin n, (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (skip i l : ℕ) • xv m₂ α s f i (skip i l) := by
  have h0 : htpy m₂ α n (CH.d F n f) s = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • xv m₂ α s f i k :=
    Finset.sum_congr rfl fun i _ => congrArg _ (val_d m₂ α s f _ _)
  rw [h0, prism_tele n (xv m₂ α s f) fun i => val_congr m₂ α s f _ _ _ _ (pa_diag i) (pt_diag i)]
  congr 2
  · exact (val_congr m₂ α s f _ _ monotone_const monotone_id pa_first pt_first).trans (val_top m₂ α s f)
  · exact (val_congr m₂ α s f _ _ monotone_const monotone_id prism_last_comp_succAbove_zero predAbove_last_comp_succAbove_id).trans (val_bot m₂ m₁ α hτ s f)
end GlobalTheory.CompanionTheory.CatPrism
