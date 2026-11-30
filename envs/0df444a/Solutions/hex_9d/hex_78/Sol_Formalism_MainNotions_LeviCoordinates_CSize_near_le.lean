-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.CSize.near_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:29.69121+00:00
-- url     : https://prove2.me/submissions/99d12d06-6392-4652-a37d-8eb4a155e440

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_bf.hex_4c.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurable_Psi
import Theorems.hex_3f.hex_37.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_near_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
import Theorems.hex_62.hex_3e.Thm_Formalism_MainNotions_LeviCoordinates_cn_nearS_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LeviCoordinates.CSize
variable {X : CData} (S : CSize X)
namespace Formalism.MainNotions.LeviCoordinates.CSize
theorem _root_.solution (hS : S.Strata) (hD : S.Density) {εN δ : ℝ} (hN : S.NearCount εN δ) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    {C₁ : ℝ} (h0 : 0 < cn_tauS X C₁) (hts : cn_tauS X C₁ ≤ 1 / 2) (hn : 2 * X.qq + 1 ≤ X.I.n) (hδ : 0 ≤ δ)
    (hsm : δ * X.qq * X.I.n * X.I.f ≤ 1 / 100) :
    ∫⁻ x in S.Mod C₁, X.nearS εN x ∂X.μ ≤
      ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J,
        ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re) * (ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) *
          (2 * ENNReal.ofReal (∏ a, (2 * (X.I.f : ℝ) * c.blocksFun a * Real.log (1 / (2 * cn_tauS X C₁)))))) := by
  set M : ℝ≥0∞ := ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re) with hM
  set G : ∀ J : ℕ, Composition J → X.I.GA → ℝ≥0∞ := fun J c =>
    (S.str J c).indicator fun x => M * cn_Psi c.blocksFun (X.I.n - 2 * J) X.I.f δ (cn_tauS X C₁) (S.tau J c x) with hG
  have hGm : ∀ J c, Measurable (G J c) := fun J c =>
    (((cn_measurable_Psi _ _ _ _ _).comp (hS.2.2.1 J c)).const_mul M).indicator (hS.2.1 J c)
  have hpt : ∀ x ∈ S.Mod C₁, X.nearS εN x ≤ ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, G J c x := by
    intro x hx
    rcases hS.2.2.2.1 x with hx0 | ⟨J, h1, h2, c, hc⟩
    · have := cn_nearS_le X hX εN x 0 fun T hT => by
        have : T = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
          (hT γ hγ).2 (hN.1 x hx0 γ (hT γ hγ).1.1 (hT γ hγ).1.2)
        simp [this]
      simp only [ENNReal.ofReal_zero, mul_zero] at this
      exact le_trans this zero_le
    · have h3 := cn_nearS_le X hX εN x _ (hN.2 J c x hc)
      have h4 : G J c x = M * ENNReal.ofReal (cn_cnt c.blocksFun (X.I.n - 2 * J) X.I.f δ (S.tau J c x)) := by
        simp only [hG]
        rw [Set.indicator_of_mem hc]
        unfold cn_Psi
        rw [Set.indicator_of_mem (show S.tau J c x ∈ {t : Fin c.length → ℝ | ∀ a, cn_tauS X C₁ ≤ t a} from
          fun a => le_trans hx (hS.2.2.2.2.2.2 J c x hc a)), Pi.one_apply, mul_one]
      rw [← h4] at h3
      refine le_trans h3 ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun J => ∑ c : Composition J, G J c x) (fun _ _ => zero_le)
        (Finset.mem_Icc.2 ⟨h1, h2⟩))
      exact Finset.single_le_sum (f := fun c => G J c x) (fun _ _ => zero_le) (Finset.mem_univ c)
  calc ∫⁻ x in S.Mod C₁, X.nearS εN x ∂X.μ
      ≤ ∫⁻ x in S.Mod C₁, ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, G J c x ∂X.μ :=
        setLIntegral_mono' (S.measurableSet_Mod hS C₁) hpt
    _ ≤ ∫⁻ x, ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, G J c x ∂X.μ := setLIntegral_le_lintegral _ _
    _ = ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, ∫⁻ x, G J c x ∂X.μ := by
        rw [lintegral_finsetSum _ fun J _ => Finset.measurable_sum _ fun c _ => hGm J c]
        exact Finset.sum_congr rfl fun J _ => lintegral_finsetSum _ fun c _ => hGm J c
    _ ≤ _ := by
        refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun c _ => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hJ
        simp only [hG]
        rw [lintegral_indicator (hS.2.1 J c),
          lintegral_const_mul M (show Measurable fun x => cn_Psi c.blocksFun (X.I.n - 2 * J) X.I.f δ (cn_tauS X C₁)
            (S.tau J c x) from (cn_measurable_Psi _ _ _ _ _).comp (hS.2.2.1 J c))]
        refine mul_le_mul_right ?_ _
        refine le_trans (hD J c h1 h2 _ (cn_measurable_Psi _ _ _ _ _)) (mul_le_mul_right ?_ _)
        exact cn_int_near_le c.blocksFun _ _ X.I.n X.qq δ _ (by rw [c.sum_blocksFun]; omega)
          (by rw [c.sum_blocksFun]; exact h2) hδ hsm h0 hts
end Formalism.MainNotions.LeviCoordinates.CSize
