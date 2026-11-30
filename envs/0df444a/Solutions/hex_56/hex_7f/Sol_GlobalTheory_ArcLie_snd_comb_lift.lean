-- Prove2me | solution 1 for GlobalTheory.ArcLie.snd_comb_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:39.78728+00:00
-- url     : https://prove2.me/submissions/6936c114-57d0-4b24-99fa-e0fffbb4d877

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_ArcLie_fst_lift
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_83.hex_6f.Thm_GlobalTheory_TanDeriv_derivAt_sum
import Theorems.hex_0e.hex_33.Thm_GlobalTheory_TanMod_TanSp_pt_sum
import Theorems.hex_85.hex_dc.Thm_GlobalTheory_TanMod_smT_zero_of
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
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
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
variable [GrpObj G] [GrpObj G'] (h : IsGrpPullback G' G f φ)
variable {S : Type} [CommRing S] {x' : Sp S ⟶ X'} {x : Sp S ⟶ X} (hx : x' ≫ f = x)
include h hx
variable [IsCommMonObj G']
namespace GlobalTheory.ArcLie
theorem _root_.solution {m : ℕ} (v : Fin m → (Sp (DualNumber S) ⟶ G'.left))
    (hv : ∀ i, v i ≫ G'.hom = spMap (algebraMap S (DualNumber S)) ≫ x')
    (h1 : ∀ i, spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ v i ≫ φ = (1 : Over.mk x ⟶ G).left)
    (a : Fin m → S) (w : Sp (DualNumber S) ⟶ G'.left) (hw : w ≫ G'.hom = spMap (algebraMap S (DualNumber S)) ≫ x')
    (u : Fin m → (Over.mk (spMap (algebraMap S (DualNumber S)) ≫ x) ⟶ G))
    (hu : ∀ i, (u i).left = spMap (epsMul (a i)) ≫ v i ≫ φ) (hp : (List.ofFn u).prod.left = w ≫ φ)
    (U : G'.left.Opens) (hU : ⊤ ≤ (show Sp S ⟶ G'.left from (1 : Over.mk x' ⟶ G').left) ⁻¹ᵁ U) (r : Γ(G'.left, U)) :
    (valR w U r).snd = ∑ i, a i * (valR (v i) U r).snd := by
  let b : Fin m → TanSp x' G' := fun i =>
    TanSp.mk (Over.homMk (v i) (hv i)) (smT_zero_of x' _ (fst_lift h hx _ (hv i) (h1 i)))
  have hw' : w = (∑ i, a i • b i).pt.left := by
    refine h.1.hom_ext ?_ (hw.trans (Over.w (∑ i, a i • b i).pt).symm)
    let Φ := push h (overAt x' (DualNumber S)) (spMap (algebraMap S (DualNumber S)) ≫ x)
      (by rw [← hx]; exact Category.assoc _ _ _)
    have hub : u = fun i => Φ (a i • b i).pt := funext fun i => Over.OverMorphism.ext
      ((hu i).trans (Category.assoc _ _ _).symm)
    have := map_list_prod Φ (List.ofFn fun i => (a i • b i).pt)
    rw [List.map_ofFn, List.prod_ofFn, ← TanSp.pt_sum] at this
    rw [← hp, hub]
    exact (congrArg (fun z => z.left) this).symm
  have h2 : ⊤ ≤ w ⁻¹ᵁ U := hw' ▸ TanDeriv.tan_top_le U hU _
  have h3 : ∀ i, ⊤ ≤ v i ⁻¹ᵁ U := fun i => TanDeriv.tan_top_le U hU (b i)
  rw [valR_eq _ _ h2]
  simp only [fun i => valR_eq _ _ (h3 i) r]
  exact TanDeriv.derivAt_sum b a w hw' U h2 h3 r
end GlobalTheory.ArcLie
