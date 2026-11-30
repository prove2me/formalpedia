-- Prove2me | solution 1 for GlobalTheory.WeilCube.val_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:15:51.905597+00:00
-- url     : https://prove2.me/submissions/67939fde-e189-483f-86bc-5a6ce2abb12a

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_db.hex_2b.Thm_GlobalTheory_WeilCube_exists_gen_torsion
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_WeilCube_surj_fst
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.WeilCube
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {Lr : RigLB A} (c : CubicalStr A Lr)
namespace GlobalTheory.WeilCube
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} (θ : ThetaGrp A Lr.L k T)
    (hx : θ.pt ^ k = 1) {T' : Over S} (σ : T' ⟶ T ⊗ A) (z : T'.left) (J) (hJ : Good Lr.L z J) :
    val θ.φ σ.left z J = cubN (cubV c z J) k 1 (σ ≫ fst T A ≫ θ.pt) (σ ≫ snd T A) *
      val θ.φ (lift (σ ≫ fst T A) (1 : T' ⟶ A)).left z J := by
  have hx' : (fst T A ≫ θ.pt) ^ k = 1 := by rw [← MonObj.comp_pow, hx, MonObj.comp_one]
  obtain ⟨t, ht, hv⟩ := exists_gen_torsion c k (fst T A ≫ θ.pt) (snd T A) hx'
  let n : T ⊗ A ⟶ T ⊗ A := lift (fst T A) 1
  have hn : ∀ {T'' : Over S} (τ : T'' ⟶ T ⊗ A), τ ≫ n = lift (τ ≫ fst T A) 1 := fun τ => by
    rw [comp_lift, MonObj.comp_one]
  have ev : ∀ {T'' : Over S} (τ : T'' ⟶ T ⊗ A) (z : T''.left) (J), Good Lr.L z J →
      val (LB.mulGen Lr.L _ _ _ _ t (LB.pullGen Lr.L _ _ θ.φ n.left)) τ.left z J =
        cubN (cubV c z J) k 1 (τ ≫ fst T A ≫ θ.pt) (τ ≫ snd T A) *
          val θ.φ (lift (τ ≫ fst T A) (1 : _ ⟶ A)).left z J := fun τ z J hJ =>
    (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (hv _ τ z J hJ) ((val_pull hJ _ _ _).trans (by
      rw [← Over.comp_left, hn])))
  let e : T ⟶ T ⊗ A := lift (𝟙 T) 1
  have n₀ : n.left ≫ (snd T A).left = (1 : T ⊗ A ⟶ A).left := by rw [← Over.comp_left, lift_snd]
  have n₁ : n.left ≫ (translPt A θ.pt).left = (fst T A ≫ θ.pt).left := by
    rw [← Over.comp_left]
    congr 1
    show n ≫ ((fst T A ≫ θ.pt) * snd T A) = _
    rw [MonObj.comp_mul, lift_snd, _root_.mul_one, ← Category.assoc, lift_fst]
  refine (gen_unique' Lr.isLB (fun U _ h => ?_) (fst T A).left e.left (by rw [← Over.comp_left, lift_fst, Over.id_left])
    (surj_fst hG hA T) θ.isGen (DVR.mulGen_isGen _ _ _ _ _ _ _ ht (DVR.pullGen_isGen _ _ _ _ θ.isGen n.left))
    (fun y I hI => ?_) _ σ.left z J hJ).trans (ev σ z J hJ)
  · refine (Fintype.prod_sum_type _).trans ?_
    have e₁ : ((fst T A ≫ θ.pt) * snd T A).left = (translPt A θ.pt).left := rfl
    simp only [Fin.prod_univ_succ, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ, n₀, n₁, e₁,
      Fin.prod_univ_zero]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, ofMul_one]
    module
  · refine Eq.trans ?_ (ev e y I hI).symm
    rw [lift_snd, lift_fst, (isCub_cubV c hI).N_one, _root_.one_mul]
end GlobalTheory.WeilCube
