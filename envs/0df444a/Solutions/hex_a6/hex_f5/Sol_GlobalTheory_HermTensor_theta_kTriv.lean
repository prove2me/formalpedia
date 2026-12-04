-- Prove2me | solution 1 for GlobalTheory.HermTensor.theta_kTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:12:56.957961+00:00
-- url     : https://prove2.me/submissions/55018607-0779-49c3-bc17-24a619cd41ac

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_HermTensor_theta_tmul
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_HermForm_Nondegenerate_ext_right
import Theorems.hex_de.hex_6e.Thm_GlobalTheory_HermForm_Unimodular_exists_eq
import Theorems.hex_b0.hex_b4.Thm_GlobalTheory_HermTensorKernel_kTriv_of_unimodular
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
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
variable {L : RigLB G} (c : CubicalStr G L) (hadj : IsAdj a L.L) {w : O} (hw : w + star w = 1)
include c hadj hw
namespace GlobalTheory.HermTensor
theorem _root_.solution [Module.Finite O M] [Module.Projective O M] (hu : h.Unimodular) (hK : Out.KTriv G L.L) :
    Out.KTriv A (theta t P h w L).L :=
  GlobalTheory.HermTensorKernel.kTriv_of_unimodular S G L.L O (starRingEnd O) M (fun m n => h m n) A a b t _ L.isLB (theta t P h w L).isLB
    ⟨_, (thetaCub t P h w c).isGen⟩ (theta_tmul t P h c hadj hw)
    ⟨star_star, h.add_left, h.smul_left, fun m n => (h.star_apply m n).symm⟩
    (fun l => by
      obtain ⟨n, hn⟩ := hu.exists_eq l
      exact ⟨n, fun m => (hn m).symm, fun n' hn' => hu.nondegenerate.ext_right fun m => (hn' m).symm.trans (hn m).symm⟩) hK
end GlobalTheory.HermTensor
