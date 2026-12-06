-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.pull_eq_of_natTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:10.531484+00:00
-- url     : https://prove2.me/submissions/185a353f-2330-47a4-973a-81c0760b2438

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_CompanionTheory_CatPrism_htpy_zero
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_CompanionTheory_CatPrism_htpy_spec
import Theorems.hex_f4.hex_32.Thm_GlobalTheory_CompanionTheory_CatPrism_htpy_spec_zero
import Theorems.hex_89.hex_8d.Thm_CrystallineSemistableComparison_Auxfc_htpy_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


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
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x) (j : ℕ) :
    m₁.pull j = m₂.pull j := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (m₁.hom.mapZ j z) = Submodule.Quotient.mk (m₂.hom.mapZ j z)
  rw [Submodule.Quotient.eq]
  change m₁.pullC j z.1 - m₂.pullC j z.1 ∈ (CH.cx F').B j
  have hz : CH.d F j z.1 = 0 := z.2
  cases j with
  | zero =>
    have h := htpy_spec_zero m₂ m₁ α hτ z.1
    rw [hz, htpy_zero] at h
    have h' : m₁.pullC 0 z.1 - m₂.pullC 0 z.1 = 0 := by
      rw [← neg_sub, ← h, neg_zero]
    rw [h']
    exact Submodule.zero_mem _
  | succ n =>
    have h := htpy_spec m₂ m₁ α hτ z.1
    rw [hz, htpy_zero, zero_add] at h
    refine ⟨-htpy m₂ α n z.1, ?_⟩
    change CH.d F' n (-htpy m₂ α n z.1) = _
    rw [map_neg, h, neg_sub]
end GlobalTheory.CompanionTheory.CatPrism
