-- Prove2me | solution 1 for GlobalTheory.HermTensor.thetaCub_isPullCubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:56:40.041042+00:00
-- url     : https://prove2.me/submissions/204e7980-f004-4413-8f87-b095a8abda82

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_42.hex_c0.Thm_GlobalTheory_HomComb_isPullCubical_comb
import Theorems.hex_7d.hex_ec.Thm_GlobalTheory_HermTensor_biMap_comm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
variable {S' : Scheme.{0}} {G₁ A₁ : Over S'} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj A₁] [IsCommMonObj A₁]
  {a₁ : OAct O G₁} {b₁ : OAct O A₁} (t₁ : IsTensor A₁ b₁ G₁ a₁ M) {f : S' ⟶ S} {φ : G₁.left ⟶ G.left}
  {ψ : A₁.left ⟶ A.left} (hφ : IsLinearPullback a₁ a f φ) (hψ : IsLinearPullback b₁ b f ψ)
  (hm : ∀ m, (t₁.tmul m).left ≫ ψ = φ ≫ (t.tmul m).left)
include hφ hψ hm
namespace GlobalTheory.HermTensor
theorem _root_.solution (w : O) (m : CubeMap G₁ G) (hF : m.F = φ) (he : m.e = f) {L : RigLB G} {L₁ : RigLB G₁}
    {c : CubicalStr G L} {c₁ : CubicalStr G₁ L₁} (H : m.IsPullCubical c₁ c) :
    (cubeMapOf hψ.1).IsPullCubical (thetaCub t₁ P h w c₁) (thetaCub t P h w c) := by
  have := b.hom w
  have := b₁.hom w
  subst hF
  refine isPullCubical_comb m (cubeMapOf hψ.1) he.symm _ _ _ (fun q => ?_) H
  exact (biMap_comm t P h t₁ hφ hψ hm (𝟙 A₁) (b₁.act w) (𝟙 A) (b.act w) (pushPt hψ.1.1.w (𝟙 A₁))
    (Category.comp_id _).symm ((hψ.comm w).trans (congrArg (· ≫ _) (Category.id_comp ψ).symm)) q).trans
    (congrArg (· ≫ _) (Category.id_comp ψ))
end GlobalTheory.HermTensor
