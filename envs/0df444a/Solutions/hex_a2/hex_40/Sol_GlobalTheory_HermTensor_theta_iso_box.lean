-- Prove2me | solution 1 for GlobalTheory.HermTensor.theta_iso_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:01:58.985517+00:00
-- url     : https://prove2.me/submissions/5075a8d8-a6a2-4dec-827d-3446b04d545d

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_41.hex_a3.Thm_GlobalTheory_HermTensor_bi_eq_sum
import Theorems.hex_57.hex_e2.Thm_GlobalTheory_HermTensor_cls_theta
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
variable {L : RigLB G} (c : CubicalStr G L) (hadj : IsAdj a L.L) {w : O} (hw : w + star w = 1)
include c hadj hw
omit hw
namespace GlobalTheory.HermTensor
theorem _root_.solution {k : ℕ} (l : Fin k → (M →ₗ[O] O)) (hl : ∀ m n, h m n = ∑ i, l i m * star (l i n))
    (hprim : LBIso L.L (cubeLB G ![𝟙 G, a.act w] L.L)) :
    LBIso (theta t P h w L).L (Out.boxLB L.L fun i => t.mapLeft (IsTensor.self a) (l i)) := by
  have e : cls L.L L.isLB = lam (cls L.L L.isLB) (𝟙 G) (a.act w) :=
    ((cls_eq_iff L.isLB (LB.isLB_linComb L.isLB _ _)).2 hprim).trans (cls_cube_two L.isLB _ _ _)
  refine (cls_eq_iff (theta t P h w L).isLB (LB.isLB_linComb L.isLB _ _)).1 ?_
  rw [cls_linComb L.isLB, cls_theta, bi_eq_sum t P h L.isLB ⟨c.t, c.isGen⟩ hadj l hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_smul, Category.id_comp, (t.isLinearHom_mapLeft _ (l i)).comm]
  refine Eq.trans ?_ (congrArg (pull _) e).symm
  rw [pull_lam, Category.comp_id]
end GlobalTheory.HermTensor
