-- Prove2me | solution 1 for GlobalTheory.ConstTheta.torsion_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:41.567079+00:00
-- url     : https://prove2.me/submissions/013a3a7f-1441-4493-97a5-469975f79ac0

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Theorems.hex_92.hex_20.Thm_GlobalTheory_ConstTheta_fst_comp_const
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_20.hex_57.Thm_GlobalTheory_formallyUnramified_mulA
import Theorems.hex_15.hex_6f.Thm_GlobalTheory_isNilpotent_ker_specMap
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ConstTheta
open GlobalTheory.CechPic
variable {K : Type} [Field K]
variable {A : Over (Sp (DualNumber K))} {A₀ : Over (Sp K)} [GrpObj A] [GrpObj A₀] {io : A₀.left ⟶ A.left}
  {ψ : A.left ⟶ A₀.left}
namespace GlobalTheory.ConstTheta
theorem _root_.solution [IsCommMonObj A₀]
    (hψ : IsGrpPullback A A₀ (spMap (algebraMap K (DualNumber K))) ψ) (e : io ≫ ψ = 𝟙 _) {n : ℕ}
    (hn : IsUnit (n : Γ(Sp K, ⊤))) (y : Out.baseOver _ ⟶ A) (y₀ : Out.baseOver _ ⟶ A₀) (hy : y ^ n = 1)
    (hy₀ : y₀ ^ n = 1) (h : y₀.left ≫ io = spMap (TrivSqZeroExt.fstHom K K K).toRingHom ≫ y.left) :
    y.left ≫ ψ = spMap (algebraMap K (DualNumber K)) ≫ y₀.left := by
  have := formallyUnramified_mulA _ A₀ n hn
  have hs : Function.Surjective (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) :=
    TrivSqZeroExt.fst_surjective
  have := IsClosedImmersion.spec_of_surjective _ hs
  have hnil : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    have hr' : r.fst = 0 := hr
    have hs' : s.fst = 0 := hs
    rw [Ideal.mem_bot]
    ext <;> simp [hr', hs']
  let r : Over.mk ((Out.baseOver _).hom ≫ spMap (algebraMap K (DualNumber K))) ⟶ Out.baseOver (Sp K) :=
    Over.homMk (spMap (algebraMap K (DualNumber K))) (by simp)
  have m : ∀ {T : Over (Sp K)} (p : T ⟶ A₀), p ^ n = 1 → p ≫ Out.mulA A₀ n = 1 := fun p hp => by
    rw [Out.mulA, MonObj.comp_pow, Category.comp_id, hp]
  have e₁ := m (pushHom hψ _ y) (by rw [← map_pow, hy, map_one])
  have e₂ := m (r ≫ y₀) (by rw [← MonObj.comp_pow, hy₀, MonObj.comp_one])
  refine FormallyUnramified.hom_ext (spMap (TrivSqZeroExt.fstHom K K K).toRingHom)
    (isNilpotent_ker_specMap _ hnil) (Out.mulA A₀ n).left ?_ (congrArg (fun z => z.left) (e₁.trans e₂.symm))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) h.symm).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [fst_comp_const]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
end GlobalTheory.ConstTheta
