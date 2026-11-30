-- Prove2me | solution 1 for GlobalTheory.PrimVan.acyclic_of_kuenneth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:13.676576+00:00
-- url     : https://prove2.me/submissions/1ad272a0-4c26-4993-b394-d2e34d1b3dd0

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_c1.hex_a8.Thm_GlobalTheory_PrimVan_isIntegral_left
import Theorems.hex_5d.hex_25.Thm_GlobalTheory_PrimVan_exists_fin_affine_cover
import Theorems.hex_74.hex_ae.Thm_GlobalTheory_PrimVan_eq_zero_of_conv
import Theorems.hex_1f.hex_91.Thm_GlobalTheory_PrimVan_isPullback_mul_snd
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_AbLaw_triv_trivLB
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_TrivLocus_triv_iff
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.PrimNorm
noncomputable section
open GlobalTheory GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
variable {K : Type} [Field K] {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  {M : LB B.left}
namespace GlobalTheory.PrimVan
theorem _root_.solution
    (kun : ∀ (K : Type) [Field K] (Y Y' Z : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of K)) (f' : Y' ⟶ Spec (CommRingCat.of K)) (p₁ : Z ⟶ Y) (p₂ : Z ⟶ Y') (M : LB Y) (M' : LB Y'), IsPullback p₁ p₂ f f' → M.IsLB → M'.IsLB → IsSeparated f → IsSeparated f' → ∀ (κ₁ : Type) [LinearOrder κ₁] [Fintype κ₁] (U : κ₁ → Y.Opens) (κ₂ : Type) [LinearOrder κ₂] [Fintype κ₂] (W : κ₂ → Y'.Opens) (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Z.Opens), (∀ i, IsAffineOpen (U i)) → ⨆ i, U i = ⊤ → (∀ i, IsAffineOpen (W i)) → ⨆ i, W i = ⊤ → (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → (∀ n, Module.Finite K ((cechLB f M U).homology n)) → (∀ n, Module.Finite K ((cechLB f' M' W).homology n)) → ∀ n, Module.finrank K ((cechLB (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) D).homology n) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, Module.finrank K ((cechLB f M U).homology x.1) * Module.finrank K ((cechLB f' M' W).homology x.2))
    (hB : IsAbelianScheme B) (hM : M.IsLB)
    (hadd : LBIso (M.pull μ[B].left) (tw (M.pull (fst B B).left) (M.pull (snd B B).left) 1))
    (hs : Subsingleton (LB.Sec M)) {κ : Type} [LinearOrder κ] [Fintype κ] {D : κ → B.left.Opens}
    (hD : ∀ i, IsAffineOpen (D i)) (hc : ⨆ i, D i = ⊤)
    (hfM : ∀ n, Module.Finite K ((cechLB B.hom M D).homology n))
    (hfO : ∀ n, Module.Finite K ((cechLB B.hom (Inh.trivLB _) D).homology n)) :
    (cechLB B.hom M D).Acyclic := by
  have := isIntegral_left hB
  have := hB.proper
  have hO := Inh.trivLB_isLB B.left
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : CompactSpace (B ⊗ B).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst B.hom B.hom)
  obtain ⟨m, E, hE, hEc⟩ := exists_fin_affine_cover (B ⊗ B).left
  have k₁ := kun K _ _ _ _ _ _ _ M _ isPullback_mul_snd hM hO inferInstance inferInstance
    κ D κ D _ E hD hc hD hc hE hEc hfM hfO
  have k₂ := kun K _ _ (B ⊗ B).left _ _ (fst B B).left (snd B B).left M M
    (IsPullback.of_hasPullback B.hom B.hom) hM hM inferInstance inferInstance
    κ D κ D _ E hD hc hD hc hE hEc hfM hfM
  have l₁ := isLB_tw (LB.isLB_pull hM μ[B].left) (LB.isLB_pull hO (snd B B).left) 1
  have l₂ := isLB_tw (LB.isLB_pull hM (fst B B).left) (LB.isLB_pull hM (snd B B).left) 1
  obtain ⟨w, hw⟩ := LBIso.chartPull (chartTwTriv _ (snd B B).left) (chartPullId _) hadd
  rw [Over.w μ[B], ← Over.w (fst B B)] at k₁
  have key := eq_zero_of_conv (fun n => Module.finrank K ((cechLB B.hom M D).homology n))
    (fun n => Module.finrank K ((cechLB B.hom (Inh.trivLB _) D).homology n)) ?_ ?_ fun n =>
      (k₁ n).symm.trans (Eq.trans (LinearEquiv.finrank_eq (HomologicalComplex.homologyMapIso
        (cechLBCongr _ E l₁ l₂ w hw) n).toLinearEquiv) (k₂ n))
  · intro n
    have := hfM n
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    exact Module.finrank_zero_iff.1 (key n)
  · have : Subsingleton ((cechLB B.hom M D).homology 0) :=
      ((homologyZeroEquiv B.hom M hc).toEquiv.trans (SecOnR.topEquiv B.hom M).toEquiv).subsingleton
    exact Module.finrank_zero_of_subsingleton
  · have : Nontrivial (LB.Sec (Inh.trivLB B.left)) :=
      ((TrivLocus.triv_iff (isField_of_universallyClosed K B.hom) _ hO.cover).1 (triv_trivLB _)).1
    have : Nontrivial ((cechLB B.hom (Inh.trivLB _) D).homology 0) :=
      ((homologyZeroEquiv B.hom _ hc).toEquiv.trans (SecOnR.topEquiv B.hom _).toEquiv).nontrivial
    have := hfO 0
    exact Module.finrank_pos.ne'
end GlobalTheory.PrimVan
