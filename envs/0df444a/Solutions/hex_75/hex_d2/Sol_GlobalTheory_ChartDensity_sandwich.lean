-- Prove2me | solution 1 for GlobalTheory.ChartDensity.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:43.994211+00:00
-- url     : https://prove2.me/submissions/0219e4d4-1171-4c24-a6ad-0859a8ef4f34

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_d3.hex_03.Thm_GlobalTheory_ChartDensity_hasStrict_exp
import Theorems.hex_81.hex_02.Thm_GlobalTheory_ChartDensity_exp_neg_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ChartDensity
theorem _root_.solution (S : Set A) (J : V →L[ℝ] A) (P : A →L[ℝ] V) (hP : ∀ x, P (J x) = x)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hexp : ∀ x, NormedSpace.exp (J x) ∈ S)
    (Λ : A → V) (hΛ : HasStrictFDerivAt Λ P 1) (hl : ∀ᶠ x in 𝓝 (0 : V), Λ (NormedSpace.exp (J x)) = x)
    (hr : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → NormedSpace.exp (J (Λ g)) = g) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, ‖x‖ < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ z ∈ Metric.ball x ((1 - ε) * r), ∃ y ∈ Metric.ball (0 : V) r,
        NormedSpace.exp (J y) = NormedSpace.exp (J (-x)) * NormedSpace.exp (J z)) ∧
      (∀ y ∈ Metric.ball (0 : V) r, ∃ z ∈ Metric.ball x ((1 + ε) * r),
        NormedSpace.exp (J z) = NormedSpace.exp (J x) * NormedSpace.exp (J y)) := by
  set e : V → A := fun x => NormedSpace.exp (J x) with he
  have e0 : e 0 = 1 := by simp [he]
  have d1 : HasStrictFDerivAt (fun p : V × V => e p.1) (J.comp (ContinuousLinearMap.fst ℝ V V)) 0 :=
    HasStrictFDerivAt.comp (g := e) (0 : V × V) (hasStrict_exp J) hasStrictFDerivAt_fst
  have d2 : HasStrictFDerivAt (fun p : V × V => e p.2) (J.comp (ContinuousLinearMap.snd ℝ V V)) 0 :=
    HasStrictFDerivAt.comp (g := e) (0 : V × V) (hasStrict_exp J) hasStrictFDerivAt_snd
  have d3 := d1.mul' d2
  have hm : (fun p : V × V => e p.1 * e p.2) 0 = 1 := by simp [e0]
  have d4 := HasStrictFDerivAt.comp (g := Λ) (f := fun p : V × V => e p.1 * e p.2) (0 : V × V)
    (hm ▸ hΛ) d3
  have d5 := d4.isLittleO.def h0
  have t : Tendsto (fun p : V × V => e p.1 * e p.2) (𝓝 0) (𝓝 1) := hm ▸ d3.continuousAt.tendsto
  obtain ⟨δ1, hδ1, k1⟩ := Metric.eventually_nhds_iff_ball.1 d5
  obtain ⟨δ2, hδ2, k2⟩ := Metric.eventually_nhds_iff_ball.1 (t.eventually hr)
  obtain ⟨δ3, hδ3, k3⟩ := Metric.eventually_nhds_iff_ball.1 hl
  have K1 : ∀ a b b' : V, ‖a‖ < δ1 → ‖b‖ < δ1 → ‖b'‖ < δ1 →
      ‖Λ (e a * e b) - Λ (e a * e b') - (b - b')‖ ≤ ε * ‖b - b'‖ := by
    intro a b b' ha hb hb'
    have := k1 ((a, b), (a, b')) (by
      simp [Prod.dist_eq, Prod.norm_def, ha, hb, hb'])
    simpa [e0, hP, Prod.norm_def] using this
  have K2 : ∀ a b : V, ‖a‖ < δ2 → ‖b‖ < δ2 → e (Λ (e a * e b)) = e a * e b := by
    intro a b ha hb
    exact k2 (a, b) (by simp [Prod.norm_def, ha, hb]) (hmul _ (hexp _) _ (hexp _))
  have L1 : Λ 1 = 0 := by rw [← e0]; exact hl.self_of_nhds
  have hδ : 0 < min δ1 (min δ2 δ3) := by positivity
  have m1 : min δ1 (min δ2 δ3) ≤ δ1 := min_le_left _ _
  have m2 : min δ1 (min δ2 δ3) ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min δ1 (min δ2 δ3) ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min δ1 (min δ2 δ3) / 2, by positivity, fun x hx => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min δ1 (min δ2 δ3) / 2 by positivity)] with r hr
  obtain ⟨r0, r1⟩ := hr
  have er : 0 < ε * r := by positivity
  constructor
  · intro z hz
    rw [mem_ball_iff_norm] at hz
    have hz' : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
    have hnx : ‖-x‖ = ‖x‖ := norm_neg x
    refine ⟨Λ (e (-x) * e z), ?_, K2 _ _ (by linarith) (by linarith)⟩
    have a := K1 (-x) z x (by linarith) (by linarith) (by linarith)
    have : e (-x) * e x = 1 := by simp only [he, map_neg]; exact exp_neg_mul _
    rw [this, L1, sub_zero] at a
    have b := norm_le_insert' (Λ (e (-x) * e z)) (z - x)
    rw [mem_ball_zero_iff]
    have c : (1 + ε) * ‖z - x‖ < (1 + ε) * ((1 - ε) * r) := by gcongr
    have : 0 < ε * (ε * r) := by positivity
    nlinarith
  · intro y hy
    rw [mem_ball_zero_iff] at hy
    refine ⟨Λ (e x * e y), ?_, K2 _ _ (by linarith) (by linarith)⟩
    have a := K1 x y 0 (by linarith) (by linarith) (by simpa using hδ1)
    rw [e0, mul_one, k3 x (by rw [mem_ball_zero_iff]; linarith), sub_zero] at a
    have b := norm_le_insert' (Λ (e x * e y) - x) y
    rw [mem_ball_iff_norm]
    have c : (1 + ε) * ‖y‖ < (1 + ε) * r := by gcongr
    nlinarith
end GlobalTheory.ChartDensity
