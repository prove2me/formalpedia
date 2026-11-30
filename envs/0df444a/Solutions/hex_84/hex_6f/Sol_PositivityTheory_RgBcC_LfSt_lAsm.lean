-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.lAsm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:18.574364+00:00
-- url     : https://prove2.me/submissions/017fee30-0981-4eef-a8ec-616b740b9c54

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_97.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_TwMemGLs
import Theorems.hex_99.hex_5b.Thm_PositivityTheory_RgBcC_LfSt_isMult_nonneg
import Theorems.hex_d0.hex_90.Thm_PositivityTheory_RgBcC_LfSt_isMult_props
import Theorems.hex_8c.hex_fc.Thm_PositivityTheory_RgBcC_LfSt_tw_mem_GLs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt
theorem _root_.solution : LAsm := by
  classical
  intro hHb _hFD hKC hKS hE1 hE0 _hHom hCone0 _hWE _hWS hKE hMA hCh hCone hHom hSupp
  intro n lam E Fr ε ι S Γ T hCx _ _ μ _ k val τ hk d z hd hz hz2
  obtain ⟨hopen, hconv, σ, hσ, hσ2, hmeas⟩ := hCone n
  obtain ⟨c, -, hform⟩ := hmeas μ
  obtain ⟨hksm, hkeq⟩ := isMult_props hk
  have hdG : d.val ∈ GLs n := ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit d)).ne_zero
  have hch := hCh n lam E Fr ε ι S Γ T hCx μ k val τ hk
  have hkΓ : ∀ y ∈ GLs n, Γ * k y = k y * Γ := fun y hy => (hch y hy).1
  obtain ⟨c0, hc0⟩ := hKE n
  have hsuppk : ∀ y ∈ GLs n, c0 * (1 + max τ 0) < lg y → k y = 0 :=
    (hc0 μ E).2 k val (max τ 0) (le_max_right _ _) (isMult_nonneg hk)
  set R := c0 * (1 + max τ 0) with hRdef
  obtain ⟨hKsm, hKΓ, hKch⟩ := hKC n lam E Fr ε ι S Γ T hCx σ hσ hσ2 k hksm hkeq (fun y hy => hch y hy) d.val hdG c
  obtain ⟨C, hCU, hCc, hCsupp⟩ := hKS hSupp n E.V σ hσ hσ2 Fr k Γ T R hsuppk z hz hz2 c
  have hK : Kc σ c Fr k Γ T d.val = Kc σ c Fr k Γ T (diagonal z) := by rw [hd]
  set K' : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) → (E.V →L[ℂ] E.V) := fun y =>
    if y ∈ cone n ×ˢ cone n then Kc σ c Fr k Γ T d.val y else 0 with hK'def
  have hUU : IsOpen (cone n ×ˢ cone n) := hopen.prod hopen
  have hKK' : ∀ y ∈ cone n ×ˢ cone n, K' =ᶠ[𝓝 y] Kc σ c Fr k Γ T d.val := fun y hy =>
    Filter.eventually_of_mem (hUU.mem_nhds hy) fun y' hy' => by simp only [hK'def, if_pos hy']
  obtain ⟨hherm, htr, -, -, -, -, -, hoPt⟩ := hHb n
  have hH := hHom (Fin n × Fin n) E.V (fun i => ε (hb i)) (fun i => ι (hb i)) S Γ (cone n) (oPt n) K' hopen hconv hoPt
    (fun i j => by
      rw [hCx.car (hb i) (hb j) (hherm i) (hherm j), htr i j]
      split_ifs <;> simp)
    (fun i => hCx.Γε _) (fun i => hCx.Γι _) hCx.SΓ hCx.Ssmooth (fun s i => hCx.Sε s _) hCx.Sder
    (hKsm.congr fun y hy => by simp only [hK'def, if_pos hy])
    (fun y => by
      by_cases hy : y ∈ cone n ×ˢ cone n
      · simp only [hK'def, if_pos hy]; exact hKΓ y hy
      · simp only [hK'def, if_neg hy, mul_zero, zero_mul])
    (fun y hy => by
      rw [(hKK' y hy).fderiv_eq]
      exact hKch y hy)
    ⟨C, hCU, hCc, fun s hs v hv hvC => by
      have h1 := hCsupp s hs v hv hvC
      have hmem : (s • v + (1 - s) • oPt n, v) ∈ cone n ×ˢ cone n :=
        ⟨hconv hv hoPt hs.1 (by linarith [hs.2]) (by ring), hv⟩
      filter_upwards [h1, hKK' _ hmem] with y h1y h2y
      rw [h2y, hK]
      exact h1y⟩
  obtain ⟨R', hR'⟩ := hSupp n z hz hz2 R
  have hR1 : ∀ x ∈ GLs n, R' < lg x → k (x⁻¹ * d.val * xᴴ⁻¹) = 0 := by
    intro x hx hlt
    by_contra hne
    have hle : lg (x⁻¹ * diagonal z * xᴴ⁻¹) ≤ R := by
      by_contra hgt
      push_neg at hgt
      exact hne (hd ▸ hsuppk _ (hd ▸ tw_mem_GLs hx hdG) hgt)
    have := hR' 1 ⟨zero_le_one, le_refl _⟩ x hx x hx (by simp) hle
    linarith
  obtain ⟨hint, heq1⟩ := hE1 n lam E Fr ε ι S Γ T hCx μ σ c hσ hσ2 hform k hksm.continuousOn hkeq hkΓ d R' hR1
  have heig := (hMA n μ E k k val val τ τ hk hk).2.2.2
  have heq0 := hE0 n lam E Fr ε ι S Γ T hCx μ σ c hσ hσ2 hform k val hksm.continuousOn hkeq hkΓ ⟨R, hsuppk⟩ heig
    d z hd hz hz2
  refine ⟨hint, ?_⟩
  rw [← heq1, ← heq0]
  have e1 : ∫ v in cone n, LinearMap.trace ℂ E.V ((Γ * S 1 * K' (v, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) =
      ∫ v in cone n, LinearMap.trace ℂ E.V ((Γ * S 1 * Kc σ c Fr k Γ T d.val (v, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) :=
    setIntegral_congr_fun hopen.measurableSet fun v hv => by simp only [hK'def, if_pos (show (v, v) ∈ cone n ×ˢ cone n from ⟨hv, hv⟩)]
  have e0 : ∫ v in cone n, LinearMap.trace ℂ E.V ((Γ * S 0 * K' (oPt n, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) =
      ∫ v in cone n, LinearMap.trace ℂ E.V ((Γ * S 0 * Kc σ c Fr k Γ T d.val (oPt n, v) : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) :=
    setIntegral_congr_fun hopen.measurableSet fun v hv => by
      simp only [hK'def, if_pos (show (oPt n, v) ∈ cone n ×ˢ cone n from ⟨hoPt, hv⟩)]
  rw [← e1, ← e0]
  exact hH
end PositivityTheory.RgBcC.LfSt
