-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.pmaps_psiOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:00:49.253874+00:00
-- url     : https://prove2.me/submissions/84176e9b-3364-4707-b00a-ffb66706f95c

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_70.hex_c5.Thm_GlobalTheory_ArcSpecialise_pmaps_of_val
import Theorems.hex_3a.hex_b1.Thm_GlobalTheory_ArcSpecialise_psiOn_agree
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_c1.hex_b4.Thm_GlobalTheory_PsiEvenPull_psi_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R} {D' : DegPre R'}
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution {g : R →+* R'} (hD : IsPullDeg g D D') {Wo : (Spec (CommRingCat.of R)).Opens} (ψ : PsiOn D Wo)
    {Y : Scheme.{0}} (s : Y ⟶ (TK R').left) (zo : Y ⟶ (TW Wo).left) (hz : zo ≫ Wo.ι = s ≫ jK R' ≫ specOf g)
    (x : D'.X) :
    (s ≫ D'.xK x) ≫ PsiEvenPull.proj hD = 𝟙 _ ≫ zo ≫ (toUnit (TW Wo) ≫ D.c (hD.xe x)).left ∧
    PMaps hD.w (K := PUnit) (fun _ => s ≫ D'.xK x) (fun _ => zo ≫ (toUnit (TW Wo) ≫ D.c (hD.xe x)).left)
      (fun _ => -1) (LB.pullGen _ _ _ (D'.psi x) s) (LB.pullGen _ _ _ (ψ.psi (hD.xe x)) zo) (𝟙 _) := by
  have hp : (s ≫ D'.xK x) ≫ PsiEvenPull.proj hD = 𝟙 _ ≫ zo ≫ (toUnit (TW Wo) ≫ D.c (hD.xe x)).left := by
    have hx : D'.xK x ≫ PsiEvenPull.proj hD = jK R' ≫ specOf g ≫ (D.c (hD.xe x)).left := by
      rw [← hD.c_pr x, ← Category.assoc]; rfl
    show _ = 𝟙 _ ≫ zo ≫ Wo.ι ≫ (D.c (hD.xe x)).left
    rw [Category.id_comp, ← Category.assoc zo, hz, Category.assoc, hx]
    simp only [Category.assoc]
  refine ⟨hp, pmaps_of_val ((isGen_iff _).1 hD.w_gen) D.P.isLB D'.P.isLB (fun _ => hp)
    (pullGen_isGen _ _ _ _ (D'.psi_gen _) _) (pullGen_isGen _ _ _ _ (ψ.psi_gen _) _) fun y J J' hJ hJ' => ?_⟩
  rw [val_pull hJ, val_pull hJ', Category.id_comp, Category.id_comp, Fintype.prod_unique, zpow_neg_one]
  refine (psiOn_agree ψ hD.psiW _ zo (s ≫ hD.g) (by rw [hz, Category.assoc, hD.g_comm]) hJ).trans ?_
  exact PsiEvenPull.psi_pull hD x s y hJ hJ'
end GlobalTheory.ArcSpecialise
