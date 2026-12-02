-- Prove2me | solution 1 for AnalyticReference.An.exists_nchart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:26:56.53371+00:00
-- url     : https://prove2.me/submissions/db0f7e83-ed33-4100-950d-9c66381f22f4

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_73.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPointStatement
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedChartSectionFormStatement
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Theorems.hex_31.hex_d6.Thm_AnalyticReference_An_exists_perm_first
import Theorems.hex_1f.hex_35.Thm_AnalyticReference_An_scalePerm_apply
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_9d.hex_11.Thm_GlobalTheory_T_exists_snc_adapted_chart_at_point
import Theorems.hex_2e.hex_9a.Thm_GlobalTheory_T_snc_adapted_chart_section_form
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {X : Type} [TopologicalSpace X]
namespace AnalyticReference.An
theorem _root_.solution (A : FinHolAtlas n X) (L : LocPot X) (s : X → X → ℂ) {nb : ℕ} {m : Fin nb → ℕ}
    {W : Fin nb → Set X} (hL : IsPotential A L) (hs : IsSection A L s) (snc : IsSNC A L s m W) (x₀ : X) (U : Set X)
    (hU : IsOpen U) (hx : x₀ ∈ U) : ∃ ψ a M, NChart A U L s x₀ ψ a M := by
  classical
  obtain ⟨φ, S, μ, v, hφ, hx0, hball2, hφ0, hsrc, hμ, hv, hv0, hsv⟩ :=
    GlobalTheory.T.exists_snc_adapted_chart_at_point n X A L s nb m W snc x₀
  obtain ⟨hbd, M, hM⟩ := GlobalTheory.T.snc_adapted_chart_section_form n X A L s hL hs x₀ φ S μ v hφ hball2 hsrc hμ hv hv0 hsv
  have h0t : (0 : Fin n → ℂ) ∈ φ.target := hball2 (by simp)
  have hs0 : φ.symm 0 = x₀ := by rw [← hφ0]; exact φ.left_inv hx0
  have hnhds : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (0 : Fin n → ℂ) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds h0t) ?_
    exact (φ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hs0]; exact hU.mem_nhds hx)
  obtain ⟨δ', hδ', hδball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hδ : 0 < min δ' 1 := lt_min hδ' one_pos
  have hδ1 : min δ' 1 ≤ 1 := min_le_right _ _
  have hδδ' : min δ' 1 ≤ δ' := min_le_left _ _
  obtain ⟨σ, hσ⟩ := exists_perm_first S
  let Lδ := scalePerm (min δ' 1) hδ σ
  let ψ := φ.transHomeomorph Lδ.toHomeomorph.symm
  have hψs : ∀ t, ψ.symm t = φ.symm (Lδ t) := fun t => rfl
  have hψ : ∀ x, ψ x = Lδ.symm (φ x) := fun x => rfl
  have hψtgt : ∀ t, t ∈ ψ.target ↔ Lδ t ∈ φ.target := fun t => Iff.rfl
  have hnorm : ∀ t : Fin n → ℂ, ‖t‖ < 1 → ‖Lδ t‖ < min δ' 1 := by
    intro t ht
    refine (pi_norm_lt_iff hδ).2 fun i => ?_
    rw [scalePerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have : ‖t (σ i)‖ < 1 := (norm_le_pi_norm t (σ i)).trans_lt ht
    nlinarith [norm_nonneg (t (σ i))]
  refine ⟨ψ, S.card, M, ?_, ?_, ?_, by simpa using S.card_le_univ, ?_⟩
  · intro j
    constructor
    · intro y hy
      have hy' : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' φ.source := hy
      exact ((Lδ.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).analyticAt _).comp ((hφ j).1 y hy')
    · intro y hy
      have hy' : Lδ y ∈ φ.target ∩ φ.symm ⁻¹' (A.chart j).source := hy
      exact ((hφ j).2 _ hy').comp ((Lδ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).analyticAt y)
  · exact hx0
  · rw [hψ, hφ0, map_zero]
  · intro t ht
    have ht1 : ‖t‖ < 1 := by simpa using ht
    have hz : ‖Lδ t‖ < min δ' 1 := hnorm t ht1
    have hzb : Lδ t ∈ ball (0 : Fin n → ℂ) δ' := by simpa using hz.trans_le hδδ'
    have hzmem := hδball hzb
    have hz2 : Lδ t ∈ closedBall (0 : Fin n → ℂ) 2 := by
      rw [mem_closedBall_zero_iff]; linarith
    have hzero : ∀ i, Lδ t i = 0 ↔ t (σ i) = 0 := by
      intro i
      rw [scalePerm_apply]
      simp [hδ.ne']
    have hbdry : ψ.symm t ∈ bdry s ↔ ∃ i : Fin n, (i : ℕ) < S.card ∧ t i = 0 := by
      rw [hψs, hbd _ hzmem.1]
      constructor
      · rintro ⟨i, hi, h0⟩
        exact ⟨σ i, (hσ i).1 hi, (hzero i).1 h0⟩
      · rintro ⟨j, hj, h0⟩
        exact ⟨σ.symm j, (hσ _).2 (by simpa using hj), (hzero _).2 (by simpa using h0)⟩
    refine ⟨(hψtgt t).2 hzmem.1, by rw [hψs]; exact hzmem.2, hbdry, ?_⟩
    intro hnb
    have hall : ∀ i ∈ S, t (σ i) ≠ 0 := fun i hi h0 => hnb (hbdry.2 ⟨σ i, (hσ i).1 hi, h0⟩)
    have hrw : |rW L s (ψ.symm t) - rLoc S μ (Lδ t)| ≤ M := hM _ hz2 hnb
    have hloc : logR S.card t ≤ rLoc S μ (Lδ t) := by
      unfold logR rLoc
      have hsum : (∑ i : Fin n, if (i : ℕ) < S.card then Real.log (1 / ‖t i‖ ^ 2) else 0) =
          ∑ i ∈ S, Real.log (1 / ‖t (σ i)‖ ^ 2) := by
        calc (∑ i : Fin n, if (i : ℕ) < S.card then Real.log (1 / ‖t i‖ ^ 2) else 0)
            = ∑ i : Fin n, (if ((σ i : Fin n) : ℕ) < S.card then Real.log (1 / ‖t (σ i)‖ ^ 2) else 0) :=
              (Equiv.sum_comp σ (fun i : Fin n =>
                if (i : ℕ) < S.card then Real.log (1 / ‖t i‖ ^ 2) else 0)).symm
          _ = ∑ i : Fin n, (if i ∈ S then Real.log (1 / ‖t (σ i)‖ ^ 2) else 0) :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hi : i ∈ S
                · rw [if_pos ((hσ i).1 hi), if_pos hi]
                · rw [if_neg (fun h => hi ((hσ i).2 h)), if_neg hi]
          _ = ∑ i ∈ S, Real.log (1 / ‖t (σ i)‖ ^ 2) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      gcongr with i hi
      have hx : 0 < ‖t (σ i)‖ := norm_pos_iff.2 (hall i hi)
      have hx1 : ‖t (σ i)‖ < 1 := (norm_le_pi_norm t (σ i)).trans_lt ht1
      have hLi : ‖Lδ t i‖ = min δ' 1 * ‖t (σ i)‖ := by
        rw [scalePerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have hpos : 0 < min δ' 1 * ‖t (σ i)‖ := mul_pos hδ hx
      have hA : 0 ≤ Real.log (1 / ‖t (σ i)‖ ^ 2) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hB : Real.log (1 / ‖t (σ i)‖ ^ 2) ≤ Real.log (4 / ‖Lδ t i‖ ^ 2) := by
        rw [hLi]
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : min δ' 1 ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖t (σ i)‖]
      have hμ1 : (1 : ℝ) ≤ μ i := by exact_mod_cast hμ i hi
      nlinarith
    have := (abs_le.1 hrw).1
    linarith
end AnalyticReference.An
