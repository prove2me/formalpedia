-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.htpy_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:25.977528+00:00
-- url     : https://prove2.me/submissions/a65cf283-1bee-407f-bb5a-1afbdb035512

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_db.hex_8c.Thm_GlobalTheory_CompanionTheory_CatPrism_val_congr
import Theorems.hex_e7.hex_59.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_cancel
import Theorems.hex_3b.hex_4e.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_skip
import Theorems.hex_ce.hex_c4.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_skip
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_CompanionTheory_CatPrism_hd_eq
import Theorems.hex_f2.hex_d2.Thm_GlobalTheory_CompanionTheory_CatPrism_dh_eq
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_CompanionTheory_CatPieces_val_congr
import Theorems.hex_16.hex_34.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_congr
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
    (f : CH.Cn F (n + 1)) :
    htpy m₂ α (n + 1) (CH.d F (n + 1) f) + CH.d F' n (htpy m₂ α n f) = m₂.pullC (n + 1) f - m₁.pullC (n + 1) f := by
  funext s
  change htpy m₂ α (n + 1) (CH.d F (n + 1) f) s + CH.d F' n (htpy m₂ α n f) s = m₂.pullC (n + 1) f s - m₁.pullC (n + 1) f s
  rw [hd_eq m₂ m₁ α hτ, dh_eq]
  exact (add_assoc _ _ _).trans ((congrArg _ (prism_cancel n (fun i l => xv m₂ α s f i (skip i l))
    (fun j l => val m₂ α s f (pa_mono l) ((sa_mono j).comp (pt_mono l)))
    (fun i l => val_congr m₂ α s f _ _ _ _ (pa_skip i l) (pt_skip i l)))).trans (add_zero _))
end GlobalTheory.CompanionTheory.CatPrism
