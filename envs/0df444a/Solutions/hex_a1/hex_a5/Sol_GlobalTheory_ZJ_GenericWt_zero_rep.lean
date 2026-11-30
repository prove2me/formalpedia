-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.zero_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:34:22.045697+00:00
-- url     : https://prove2.me/submissions/51f8df3c-9607-4cb8-941e-af60e9b8da9d

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution {S : Scheme.{0}} (X : Over S) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {J : Type}
    (p q : J → Γ(X.left, ⊤)) :
    ∃ (Z : Over S) (z : Z ⟶ X), LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧
      (∀ i, z.left.appTop.hom (p i) = z.left.appTop.hom (q i)) ∧
      ∀ (Y : Over S) (y : Y ⟶ X), (∀ i, y.left.appTop.hom (p i) = y.left.appTop.hom (q i)) →
        ∃ φ : Y ⟶ Z, φ ≫ z = y := by
  let A : Over S := Over.mk (𝔸(J; S) ↘ S)
  have : IsSeparated A.hom := inferInstanceAs (IsSeparated (𝔸(J; S) ↘ S))
  let f : X ⟶ A := Over.homMk (AffineSpace.homOfVector X.hom p) (AffineSpace.homOfVector_over _ _)
  let g : X ⟶ A := Over.homMk (AffineSpace.homOfVector X.hom q) (AffineSpace.homOfVector_over _ _)
  have key : ∀ (Y : Over S) (y : Y ⟶ X), y ≫ f = y ≫ g ↔
      ∀ i, y.left.appTop.hom (p i) = y.left.appTop.hom (q i) := by
    intro Y y
    have e : ∀ (v : J → Γ(X.left, ⊤)) i,
        (y.left ≫ AffineSpace.homOfVector X.hom v).appTop.hom (AffineSpace.coord S i) = y.left.appTop.hom (v i) := by
      intro v i
      rw [Scheme.Hom.comp_appTop]
      exact congrArg y.left.appTop.hom (AffineSpace.homOfVector_appTop_coord X.hom v i)
    constructor
    · intro h i
      have h' : y.left ≫ AffineSpace.homOfVector X.hom p = y.left ≫ AffineSpace.homOfVector X.hom q :=
        congrArg (fun k : Y ⟶ A => k.left) h
      rw [← e p, ← e q, h']
    · intro h
      have h' : y.left ≫ AffineSpace.homOfVector X.hom p = y.left ≫ AffineSpace.homOfVector X.hom q :=
        AffineSpace.hom_ext (by simp) fun i => (e p i).trans ((h i).trans (e q i).symm)
      exact Over.OverMorphism.ext h'
  have : IsClosedImmersion (equalizer.ι f g).left := inferInstance
  refine ⟨equalizer f g, equalizer.ι f g, ?_, ?_, (key _ _).1 (equalizer.condition f g), fun Y y h =>
    ⟨equalizer.lift y ((key _ _).2 h), equalizer.lift_ι _ _⟩⟩
  · rw [← Over.w (equalizer.ι f g)]; infer_instance
  · rw [← Over.w (equalizer.ι f g)]; infer_instance
end GlobalTheory.ZJ.GenericWt
