-- Prove2me | solution 1 for GlobalTheory.CM.hasType_of_isTen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:49:48.085504+00:00
-- url     : https://prove2.me/submissions/c05404ee-d36d-4b10-91a9-dc4532c71e1c

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetCondTensorDefinite
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorLieBasisExists
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieMultTensorOfFinrank
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_CM_lieMult_tensor_of_finrank
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CM_LieChar_ell_char
import Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CM_OK_isDedekindDomain_and_projective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_16.hex_f1.Thm_GlobalTheory_TensorDet_finrank_eigenSub
import Theorems.hex_0c.hex_b7.Thm_GlobalTheory_TensorDet_rightAction_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM
open GlobalTheory.TensorDet GlobalTheory.Serre
namespace GlobalTheory.CM
theorem _root_.solution : Out.PolBaseChangeSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [CharZero R] (ω : R) (C : Ell H R ω) (D : Datum H) (h : D.La → D.La → OK H) (T : PAT H (Sp R)), Nonempty (IsTen C D h T) → HasType H T.t.act (2 * ω - 1) (D.p + D.q) 0 := by
  rintro - E _ _ _ H R _ _ ω C D h T ⟨t⟩ k _ _ β hβ χ
  have : CharZero k := β.charZero_iff hβ |>.1 inferInstance
  obtain ⟨κ, hκw, hκ⟩ := LieChar.ell_char E H R ω C
  obtain ⟨-, hgen, -, -, -, hM⟩ := OK_isDedekindDomain_and_projective E H
  obtain ⟨_, _, -⟩ := hM D.La D.fin D.proj
  let _ : Algebra (OK H) k := (β.comp κ).toAlgebra
  have := C.P.smoothDim
  have key := lieMult_tensor_of_finrank (SmoothOfRelativeDimension.smooth C.P.g C.P.A.hom) C.v C.basis C.act κ
    T.t.act t.ten hκ t.lin β (fun _ => rfl) χ
  have hw : algebraMap (OK H) (𝓞 E) (wK H) = H.w0 := rfl
  have hrt : algebraMap (OK H) (𝓞 E) (2 * wK H - 1) = H.rt := by
    rw [map_sub, map_mul, hw, map_ofNat, H.two_weight_eq_one_add_root, map_one, add_sub_cancel_left]
  have hr : β (2 * ω - 1) = algebraMap (OK H) k (2 * wK H - 1) := by
    change _ = β (κ _)
    simp only [map_sub, map_mul, map_ofNat, map_one, hκw]
  rw [hr]
  refine ⟨fun h => key _ ((finrank_eigenSub χ (RingHom.ext fun c => ?_)).trans D.rank), fun h => ?_⟩
  · have hw' : χ (algebraMap (OK H) (𝓞 E) (wK H)) = algebraMap (OK H) k (wK H) := by
      rw [← hrt] at h
      simp only [map_sub, map_mul, map_ofNat, map_one] at h
      linear_combination h / 2
    obtain ⟨m, rfl, -⟩ := hgen c
    simp only [RingHom.comp_apply, map_add, map_mul, map_intCast, hw']
  · refine key _ (Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun y hy => ?_))
    have h1 := EigenSplit.mem_eigenSub.1 hy H.rt
    have h2 : rightAction k (OK H) (𝓞 E) D.La H.rt = algebraMap (OK H) k (2 * wK H - 1) • LinearMap.id := by
      ext m
      simp only [TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, rightAction_tmul, LinearMap.smul_apply,
        LinearMap.id_apply]
      rw [← hrt, algebraMap_smul, TensorProduct.tmul_smul, ← algebraMap_smul k]
    rw [h2] at h1
    have h3 : (χ H.rt - algebraMap (OK H) k (2 * wK H - 1)) • y = 0 := by
      rw [sub_smul, ← h1]; exact sub_self _
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
end GlobalTheory.CM
