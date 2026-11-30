-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_nearA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:38.61672+00:00
-- url     : https://prove2.me/submissions/b954ee5e-cde1-4ff0-899d-9aa10594a121

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_89.hex_56.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_DS_umat_mem_UJset_b3269b32f00f5f12
import Theorems.hex_ca.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_cvA_near
import Theorems.hex_e0.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_norm_sub_one_le_of_hsdA
import Theorems.hex_1a.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_contDiff_bumpA
import Theorems.hex_47.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_bumpA_nonneg
import Theorems.hex_3f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_hsdA_lt_of_bumpA
import Theorems.hex_02.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_bumpA_conj
import Theorems.hex_6e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_tsupport_bumpA
import Theorems.hex_97.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_hasCompactSupport_bumpA
import Theorems.hex_ca.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_one_mem_UJsetA
import Theorems.hex_38.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_integral_bumpA_pos
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    (h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ U) {m : ℕ} (b : Fin m → H) {η : ℝ} (hη : 0 < η) :
    ∃ α, AdmA ε U α ∧ ∀ i, ‖cvA ε σ α (b i) - b i‖ ≤ η := by
  obtain ⟨r₁, hr₁, hU₁⟩ := Metric.isOpen_iff.mp hU 1 h1
  have hev : ∀ᶠ M in 𝓝[UJset ε] (1 : Matrix (Fin n) (Fin n) ℂ), ∀ i, dist (σ M (b i)) (σ 1 (b i)) < η :=
    Filter.eventually_all.mpr (fun i => Metric.tendsto_nhds.mp (hσ.2.2 (b i) 1 (one_mem_UJsetA ε)) η hη)
  obtain ⟨r₂, hr₂, hU₂⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s < r₁ ∧ s < r₂ :=
    ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂),
      by linarith [min_le_left r₁ r₂, half_lt_self (lt_min hr₁ hr₂)],
      by linarith [min_le_right r₁ r₂, half_lt_self (lt_min hr₁ hr₂)]⟩
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs0.le
  have hδ : 0 < s ^ 2 := by positivity
  have hc := integral_bumpA_pos ε hδ
  generalize hcd : (∫ g : Formalism.REAL.UJ ε, bumpA (s ^ 2) (Formalism.MainNotions.S.umat g) ∂(Formalism.REAL.muG ε)) = c at hc
  have hφc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => bumpA (s ^ 2) M / c) :=
    (contDiff_bumpA (s ^ 2)).continuous.div_const c
  have hsupp : Function.support (fun M : Matrix (Fin n) (Fin n) ℂ => bumpA (s ^ 2) M / c)
      ⊆ Function.support (bumpA (n := n) (s ^ 2)) := by
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have hφs : HasCompactSupport (fun M : Matrix (Fin n) (Fin n) ℂ => bumpA (s ^ 2) M / c) :=
    (hasCompactSupport_bumpA (s ^ 2)).mono hsupp
  have hφ0 : ∀ M : Matrix (Fin n) (Fin n) ℂ, 0 ≤ (fun M : Matrix (Fin n) (Fin n) ℂ => bumpA (s ^ 2) M / c) M :=
    fun M => div_nonneg (bumpA_nonneg _ _) hc.le
  have hφ1 : ∫ g : Formalism.REAL.UJ ε, (fun M : Matrix (Fin n) (Fin n) ℂ => bumpA (s ^ 2) M / c) (Formalism.MainNotions.S.umat g)
      ∂(Formalism.REAL.muG ε) = 1 := by
    show ∫ g : Formalism.REAL.UJ ε, bumpA (s ^ 2) (Formalism.MainNotions.S.umat g) / c ∂(Formalism.REAL.muG ε) = 1
    rw [integral_div, hcd, div_self hc.ne']
  refine ⟨fun M => ((bumpA (s ^ 2) M / c : ℝ) : ℂ), ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_bumpA (s ^ 2)).div_const c)
  · exact hφs.comp_left Complex.ofReal_zero
  · intro M hM
    apply hU₁
    have hsupp' : Function.support (fun M : Matrix (Fin n) (Fin n) ℂ => ((bumpA (s ^ 2) M / c : ℝ) : ℂ))
        ⊆ Function.support (bumpA (n := n) (s ^ 2)) := by
      intro x hx
      rw [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      simp [h0]
    have hM' : M ∈ tsupport (bumpA (n := n) (s ^ 2)) := closure_mono hsupp' hM
    have hn := norm_sub_one_le_of_hsdA (tsupport_bumpA (s ^ 2) hM')
    rw [hsq] at hn
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  · intro k hk g
    obtain ⟨hk1, -⟩ := hk
    show ((bumpA (s ^ 2) (k * g * star k) / c : ℝ) : ℂ) = ((bumpA (s ^ 2) g / c : ℝ) : ℂ)
    rw [bumpA_conj hk1]
  · refine cvA_near hσ hφc hφs hφ0 hφ1 (fun g hg => ?_)
    have hb : bumpA (s ^ 2) (Formalism.MainNotions.S.umat g) ≠ 0 := by
      intro h0
      apply hg
      simp [h0]
    have hn := norm_sub_one_le_of_hsdA (hsdA_lt_of_bumpA hb).le
    rw [hsq] at hn
    have hmem : Formalism.MainNotions.S.umat g ∈ Metric.ball (1 : Matrix (Fin n) (Fin n) ℂ) r₂ ∩ UJset ε := by
      refine ⟨?_, umat_mem_UJset ε g⟩
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have h3 : ∀ j, dist (σ (Formalism.MainNotions.S.umat g) (b j)) (σ 1 (b j)) < η := hU₂ hmem
    have h4 := h3 i
    rw [hσ.1.1, ContinuousLinearMap.one_apply, dist_eq_norm] at h4
    exact h4.le
end ReciprocityTheory.ChartRestriction.DS
