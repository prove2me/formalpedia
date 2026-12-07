-- Prove2me | solution 1 for GlobalTheory.ThK.TorusCentre.fixes_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:11.220615+00:00
-- url     : https://prove2.me/submissions/c91ca6e2-681e-45f0-bd5a-42e9f0da55e9

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_7e.hex_a3.Thm_GlobalTheory_ThK_TorusCentre_orth_alt
import Theorems.hex_fe.hex_7f.Thm_GlobalTheory_ThK_TorusCentre_vecMul_J_map_eq_zero_of_isAdapted
import Theorems.hex_8d.hex_a0.Thm_P2M_GlobalTheory_ThK_TorusCentre_orth_y__98fd28ab70df
import Theorems.hex_22.hex_00.Thm_GlobalTheory_ThK_TorusCentre_form_yx
import Theorems.hex_c5.hex_89.Thm_GlobalTheory_ThK_TorusCentre_dotProduct_J_c_eq_neg_of_pairing
import Theorems.hex_b5.hex_6a.Thm_P2M_GlobalTheory_ThK_TorusCentre_pair___6e23550ca301
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_ThK_TorusCentre_eq_zero_of_pair
import Theorems.hex_e5.hex_7e.Thm_GlobalTheory_ThK_TorusCentre_cA_incV
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_ThK_TorusCentre_incM_mulVec
import Theorems.hex_60.hex_51.Thm_GlobalTheory_ThK_TorusCentre_incV_vecMul
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_ThK_TorusCentre_incM_mul
import Theorems.hex_7a.hex_91.Thm_GlobalTheory_ThK_TorusCentre_incM_transpose
import Theorems.hex_e0.hex_e3.Thm_GlobalTheory_ThK_TorusCentre_incM_cA
import Theorems.hex_a5.hex_c0.Thm_GlobalTheory_ThK_TorusCentre_incV_zero
import Theorems.hex_23.hex_6c.Thm_GlobalTheory_ThK_TorusCentre_incV_form
import Theorems.hex_be.hex_99.Thm_GlobalTheory_ThK_TorusCentre_span_A
import Theorems.hex_7f.hex_50.Thm_GlobalTheory_ThK_TorusCentre_unitary_pair
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}
namespace GlobalTheory.ThK.TorusCentre
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hH : H.IsAdapted σ B W W₁ i₀ i₁)
    (hJ₁ : W₁.J.det ≠ 0) (q : UA σ W.J) (hqx : mat q *ᵥ incV F H.x = incV F H.x)
    (hqι : ∀ z, mat q *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z) :
    ∃ β : AE F E, mat q *ᵥ incV F H.y = incV F H.y + β • incV F H.x := by
  let c : AE F E →+* AE F E := (cA σ).toRingHom
  obtain ⟨u, a, b, hv⟩ := span_A hσ hW hH hJ₁ (mat q *ᵥ incV F H.y - incV F H.y)
  have h3x : (incM F H.ι)ᵀ *ᵥ (incM F W.J *ᵥ fun i => c (incV F H.x i)) = 0 := by
    rw [cA_incV, incM_mulVec, ← incM_transpose, incM_mulVec, orth_alt hH, incV_zero]
  have hxx : incV F H.x ⬝ᵥ incM F W.J *ᵥ (fun i => c (incV F H.x i)) = 0 := by
    rw [incV_form, hH.xx, map_zero]
  have hyx : incV F H.y ⬝ᵥ incM F W.J *ᵥ (fun i => c (incV F H.x i)) = -1 := by
    rw [incV_form, form_yx hσ hW hH, map_neg, map_one]
  have h1 : (incM F H.ι)ᵀ * incM F W.J * (incM F H.ι).map c = incM F W₁.J := by
    rw [incM_cA, ← incM_transpose, ← incM_mul, ← incM_mul, hH.gram]
  have h4x : incV F H.x ᵥ* (incM F W.J * (incM F H.ι).map c) = 0 := by
    rw [incM_cA, ← incM_mul, incV_vecMul, vecMul_J_map_eq_zero_of_isAdapted hσ hW hH, incV_zero]
  have h4y : incV F H.y ᵥ* (incM F W.J * (incM F H.ι).map c) = 0 := by
    rw [incM_cA, ← incM_mul, incV_vecMul, orth_y' hσ hW hH, incV_zero]
  have hb := dotProduct_J_c_eq_neg_of_pairing c h3x hxx hyx u a b
  have hu := pair_ι c h1 h4x h4y u a b
  rw [← hv, sub_dotProduct] at hb
  conv at hb => lhs; lhs; rw [← hqx]
  rw [unitary_pair, sub_self] at hb
  have hu' : ∀ u' : Fin d₁ → AE F E, (u ᵥ* incM F W₁.J) ⬝ᵥ (fun i => c (u' i)) = 0 := by
    intro u'
    rw [← hu u', ← hv, sub_dotProduct]
    conv => lhs; lhs; rw [← hqι u']
    rw [unitary_pair, sub_self]
  have hdet : IsUnit (incM F W₁.J).det := by
    have : (incM F W₁.J).det = inclR (F := F) (AF F) W₁.J.det := (RingHom.map_det _ _).symm
    rw [this]
    exact (isUnit_iff_ne_zero.2 hJ₁).map _
  have hu0 := eq_zero_of_pair c hdet u hu'
  have hb0 : b = 0 := neg_eq_zero.1 hb.symm
  refine ⟨a, ?_⟩
  rw [hu0, hb0, Matrix.mulVec_zero, zero_add, zero_smul, add_zero] at hv
  rw [← hv]; abel
end GlobalTheory.ThK.TorusCentre
