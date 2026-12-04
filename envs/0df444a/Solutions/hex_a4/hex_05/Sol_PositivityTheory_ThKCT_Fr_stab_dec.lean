-- Prove2me | solution 1 for PositivityTheory.ThKCT.Fr.stab_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:24:59.756528+00:00
-- url     : https://prove2.me/submissions/4384213f-5bc1-42dd-bb96-16e4a4c635df

import Definitions.hex_e2.hex_a1.Def_Development_WeilBound_ThetaLifts_SmallCones_ColsOfMul
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Theorems.hex_58.hex_01.Thm_PositivityTheory_ThKCT_Fr_IsFr_ad
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_e5.hex_c7.Thm_P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867
import Theorems.hex_c8.hex_b4.Thm_PositivityTheory_ThKCT_Fr_mem_unip
import Theorems.hex_71.hex_d7.Thm_PositivityTheory_ThKCT_Fr_exists_levi
import Theorems.hex_84.hex_6d.Thm_PositivityTheory_ThKCT_Fr_levi_inv
import Theorems.hex_13.hex_5c.Thm_PositivityTheory_ThKCT_Fr_levi_vec
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0e.hex_72.Thm_PositivityTheory_ThKCT_Fr_IsFr_isUnit_det
import Theorems.hex_97.hex_09.Thm_PositivityTheory_ThKCT_Fr_IsFr_stab
import Theorems.hex_cd.hex_dd.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_isUnit_det
import Theorems.hex_fb.hex_f6.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_stab
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_93.hex_96.Thm_PositivityTheory_ThKG_Tow_Levi_exists_levi
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi (sig_sig cA_cA exists_UA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
variable {ε : E} {A' : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) E}
namespace PositivityTheory.ThKCT.Fr
theorem _root_.solution (hσ : IsCMExt F E σ) (h : IsFr (σ : E →+* E) ε Y.J Y₁.J H.ι H.x H.y A') (hd : Y.J.det ≠ 0) (p : UA σ Y.J)
    (t : (AE F E)ˣ) (hp : mat p *ᵥ incV F H.x = t.1 • incV F H.x) :
    ∃ u ∈ unip σ Y H, ∃ g₁ m, IsLevi (W₁ := Y₁) H t g₁ m ∧ p = u * m ∧
      mat g₁ = (incM F A' * mat p * fr (incM F H.ι) (incV F H.x) (incV F H.y)).toBlocks₁₁ := by
  obtain ⟨g, α, e0, hg, hα⟩ := h.ad.stab t.mul_inv p.2 hp
  have hgu : IsUnit g.det := by
    have e := congrArg Matrix.det hg
    have hd' : IsUnit (incM F Y₁.J).det := by
      have := (h.isUnit_det hd.isUnit).map (inclR (F := F) (AF F))
      rwa [RingHom.map_det] at this
    rw [← e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd'
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hd')
  obtain ⟨g₁, rfl⟩ := exists_UA (σ := σ) (Matrix.mul_nonsing_inv _ hgu) hg
  obtain ⟨m, hm, -⟩ := exists_levi hσ h t g₁
  have h2 := levi_inv hm
  refine ⟨p * m⁻¹, mem_unip.2 ⟨?_, fun z => ⟨α ⬝ᵥ (mat g₁⁻¹ *ᵥ z), ?_⟩⟩, g₁, m, hm, by group, e0⟩
  · rw [mat_mul, ← Matrix.mulVec_mulVec, h2.1, Matrix.mulVec_smul, hp, smul_smul, Units.inv_mul, one_smul]
  · rw [mat_mul, ← Matrix.mulVec_mulVec, levi_vec h2]
    exact (hα _).trans (by rw [mat_cancel'])
end PositivityTheory.ThKCT.Fr
