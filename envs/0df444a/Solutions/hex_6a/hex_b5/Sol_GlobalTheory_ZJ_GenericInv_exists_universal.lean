-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.exists_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:37:50.333551+00:00
-- url     : https://prove2.me/submissions/2c879708-e556-4caa-b5a8-2e2d3fea93e7

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_ZJ_GenericInv_exists_locus
import Theorems.hex_76.hex_88.Thm_GlobalTheory_ZJ_GenericInv_le_comp
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution (C : Charts G.left) {a} (h₁ : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) (V : G.left.Opens) :
    ∃ (E : Over S) (k₀ g₀ : E ⟶ G), IsImmersion (lift k₀ g₀).left ∧ C.InK a k₀ ∧ ⊤ ≤ g₀.left ⁻¹ᵁ V ∧
      ⊤ ≤ (k₀ * g₀).left ⁻¹ᵁ V ∧ ∀ (Y : Over S) (k g : Y ⟶ G), C.InK a k → ⊤ ≤ g.left ⁻¹ᵁ V →
        ⊤ ≤ (k * g).left ⁻¹ᵁ V → ∃ q : Y ⟶ E, q ≫ k₀ = k ∧ q ≫ g₀ = g := by
  let U : (G ⊗ G).left.Opens := (fst G G).left ⁻¹ᵁ C.W a ⊓ ((snd G G).left ⁻¹ᵁ V ⊓ (fst G G * snd G G).left ⁻¹ᵁ V)
  let X : Over S := Over.mk (U.ι ≫ (G ⊗ G).hom)
  let u : X ⟶ G ⊗ G := Over.homMk U.ι rfl
  have hu : ⊤ ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  have k₁ : ⊤ ≤ (u ≫ fst G G).left ⁻¹ᵁ C.W a := hu.trans (U.ι.preimage_mono inf_le_left)
  have k₂ : ⊤ ≤ (u ≫ snd G G).left ⁻¹ᵁ V := hu.trans (U.ι.preimage_mono (inf_le_right.trans inf_le_left))
  have k₃ : ⊤ ≤ (u ≫ (fst G G * snd G G)).left ⁻¹ᵁ V :=
    hu.trans (U.ι.preimage_mono (inf_le_right.trans inf_le_right))
  obtain ⟨E, e, he, h, hE⟩ := exists_locus X (n := {l // C.wt l = C.c₀})
    (fun l => ((u ≫ fst G G).left.appLE _ ⊤ k₁).hom (C.r a l.1))
    (fun l => ((1 : X ⟶ G).left.appLE _ ⊤ (one_mem h₁ X)).hom (C.r a l.1))
  have one : ∀ {Y : Over S} (m : Y ⟶ X), (1 : Y ⟶ G).left = m.left ≫ (1 : X ⟶ G).left := fun m => by
    rw [← Over.comp_left, MonObj.comp_one]
  refine ⟨E, e ≫ u ≫ fst G G, e ≫ u ≫ snd G G, ?_, ⟨le_comp e k₁, one_mem h₁ E, fun j hj => ?_⟩,
    le_comp e k₂, ?_, fun Y k g hk hg hkg => ?_⟩
  · have : lift (e ≫ u ≫ fst G G) (e ≫ u ≫ snd G G) = e ≫ u := by ext1 <;> simp
    rw [this]
    exact inferInstanceAs (IsImmersion (e.left ≫ U.ι))
  · rw [← appTop_appLE e.left _ (e ≫ u ≫ fst G G).left rfl _ k₁, ← appTop_appLE e.left _ _ (one e) _ (one_mem h₁ X)]
    exact h ⟨j, hj⟩
  · rw [← MonObj.comp_mul, ← MonObj.comp_mul]
    exact le_comp e k₃
  · obtain ⟨hk, hk₁, hr⟩ := hk
    have hm : ⊤ ≤ (lift k g).left ⁻¹ᵁ U := by
      change ⊤ ≤ (lift k g ≫ fst G G).left ⁻¹ᵁ C.W a ⊓ ((lift k g ≫ snd G G).left ⁻¹ᵁ V ⊓
        (lift k g ≫ (fst G G * snd G G)).left ⁻¹ᵁ V)
      refine le_inf ?_ (le_inf ?_ ?_)
      · rwa [lift_fst]
      · rwa [lift_snd]
      · rwa [MonObj.comp_mul, lift_fst, lift_snd]
    have hr' : Set.range (lift k g).left ⊆ Set.range U.ι := by
      rintro _ ⟨y, rfl⟩
      rw [U.range_ι]
      exact hm (Set.mem_univ y)
    let m : Y ⟶ X := Over.homMk (IsOpenImmersion.lift U.ι (lift k g).left hr') (by
      change _ ≫ U.ι ≫ _ = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w])
    have hmu : m ≫ u = lift k g := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hmk : k.left = m.left ≫ (u ≫ fst G G).left := by
      rw [← Over.comp_left, ← Category.assoc, hmu, lift_fst]
    obtain ⟨q, hq⟩ := hE Y m fun l => by
      rw [appTop_appLE m.left _ _ hmk _ k₁ hk, appTop_appLE m.left _ _ (one m) _ (one_mem h₁ X) hk₁]
      exact hr l.1 l.2
    exact ⟨q, by rw [← Category.assoc, hq, ← Category.assoc, hmu, lift_fst],
      by rw [← Category.assoc, hq, ← Category.assoc, hmu, lift_snd]⟩
end GlobalTheory.ZJ.GenericInv
