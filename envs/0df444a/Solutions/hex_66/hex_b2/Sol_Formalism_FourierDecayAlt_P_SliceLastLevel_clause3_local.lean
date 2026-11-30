-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.clause3_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:53:01.438669+00:00
-- url     : https://prove2.me/submissions/c44c57d7-5bd8-407c-a94f-566356cada97

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Theorems.hex_3e.hex_5b.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_phi_mem
import Theorems.hex_c1.hex_43.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_cd
import Theorems.hex_0a.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_mem
import Theorems.hex_50.hex_0b.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_aB_cd
import Theorems.hex_35.hex_55.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_hasFDeriv_slice
import Theorems.hex_e3.hex_af.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_thr_facts
import Theorems.hex_4d.hex_43.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_nset_gv
import Theorems.hex_0c.hex_be.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_phi_contOn
import Theorems.hex_70.hex_bc.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_norm_psiN
import Theorems.hex_61.hex_7b.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_continuous_psiN
import Theorems.hex_8c.hex_2c.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sliceR_eq
import Theorems.hex_95.hex_59.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sizes1
import Theorems.hex_e6.hex_aa.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_slice_weight_nonneg
import Theorems.hex_1e.hex_80.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_integrable_slice_weight
import Theorems.hex_d2.hex_60.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_Gw_ck
import Theorems.hex_00.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_Gw_meas
import Theorems.hex_e8.hex_df.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_Gw_bound
import Theorems.hex_ed.hex_00.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_Fw_mem
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_Fw_not
import Theorems.hex_f8.hex_a1.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_smul_sum_smulRight
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_a0.hex_3f.Thm_Formalism_FourierDecayAlt_P_B6_continuousOn_matrix_mul
import Theorems.hex_96.hex_b1.Thm_Formalism_FourierDecayAlt_P_B6_continuousOn_of_contDiffOn_group
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_84.hex_59.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_inv
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2e.hex_95.Thm_Formalism_FourierDecayAlt_P_Ux10_ALd
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r d : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) {A : ℝ}
    {m : ℕ} {F : B.Mat k r → (Wq →L[ℂ] Wp)} (hT : TransportedAlt k r A m) (hF : B.InCC A m F) {O : Set (Fin d → ℝ)}
    {cx : (Fin d → ℝ) → Fin r → ℂ} {μx : (Fin d → ℝ) → B.Mat k 0} (hO : IsOpen O)
    (hcx : ContDiffOn ℝ ∞ cx O) (hμx : ContDiffOn ℝ ∞ μx O)
    (hx : ∀ x ∈ O, (∀ a, cx x a ≠ 0) ∧ μx x ∈ B.GV k 0) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ O) :
    ∃ u, IsOpen u ∧ x₀ ∈ u ∧ ContDiffOn ℝ (m : WithTop ℕ∞) (fun x => sliceR D F (cx x) (μx x)) (O ∩ u) := by
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨hAp, hAB, -, -⟩ := thr_facts hT
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, Metric.closedBall x₀ δ ⊆ O :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx₀)
  set Ω := Metric.ball x₀ δ with hΩdef
  have hΩO : Ω ⊆ O := Metric.ball_subset_closedBall.trans hball
  have hKX : IsCompact (Metric.closedBall x₀ δ) := isCompact_closedBall _ _
  set K := cx '' Metric.closedBall x₀ δ with hKdef
  have hK : IsCompact K := hKX.image_of_continuousOn (hcx.continuousOn.mono hball)
  have hK0 : ∀ c ∈ K, ∀ a, c a ≠ 0 := by
    rintro c ⟨x, hxK, rfl⟩
    exact (hx x (hball hxK)).1
  obtain ⟨C, hC, hs⟩ := sizes1 k r K hK hK0
  set M := max cF 0 * (((2 * r + k + 1 : ℕ) : ℝ) * C ^ 2) ^ m * C ^ (3 * Ap r A m) with hMdef
  have hM : 0 ≤ M := by
    have : (0 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) * C ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg this m))
      (Real.rpow_nonneg (le_trans zero_le_one hC) _)
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite D.haarN
  have hβ : Integrable (beta0 (k := k) (r := r) M (Ap r A m)) (D.μN.prod D.μN) := integrable_slice_weight D.haarN M hAB
  have hβ0 : ∀ ξ, 0 ≤ beta0 (k := k) (r := r) M (Ap r A m) ξ := slice_weight_nonneg hM

  have hacont : ContinuousOn (fun x => ∑ i, ‖aB k r cx μx i x‖) (Metric.closedBall x₀ δ) :=
    continuousOn_finsetSum _ fun i _ => ((aB_cd hO hcx hμx hx i).continuousOn.mono hball).norm
  obtain ⟨Ba, hBa⟩ := hKX.exists_bound_of_continuousOn hacont
  have hBa' : ∀ x ∈ Metric.closedBall x₀ δ, ∑ i, ‖aB k r cx μx i x‖ ≤ Ba := by
    intro x hx'
    have h1 := hBa x hx'
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1

  have hbd : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ∀ x ∈ Metric.closedBall x₀ δ, ∀ ξ,
      ‖Fw D F cx μx w x ξ‖ ≤ beta0 M (Ap r A m) ξ := by
    intro w hw x hxK ξ
    by_cases hξ : ξ ∈ Sn k r
    · have e := congrFun (Fw_mem (D := D) (F := F) (cx := cx) (μx := μx) (w := w) hξ) x
      rw [e, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_psiN D ξ)).trans ?_
      exact Gw_bound hT hcF hC hs ⟨x, hxK, rfl⟩ (hx x (hball hxK)).1 hξ (hx x (hball hxK)).2 w hw
    · have e := congrFun (Fw_not (D := D) (F := F) (cx := cx) (μx := μx) (w := w) hξ) x
      rw [e, norm_zero]
      exact hβ0 ξ
  have hmeas : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ∀ x ∈ O,
      AEStronglyMeasurable (Fw D F cx μx w x) (D.μN.prod D.μN) := by
    intro w hw x hxO
    exact (continuous_psiN D).aestronglyMeasurable.smul
      (Gw_meas hcF.1 _ w hw _ (phi_contOn (cx x) (μx x))
        (fun ξ hξ => phi_mem (hx x hxO).1 (nset_gv hξ.1) (nset_gv hξ.2) (hx x hxO).2))
  have hbm : ∀ x ∈ O, bmap k r cx μx x ∈ B.GV k r := bmap_mem hx
  have hbc : ContinuousOn (bmap k r cx μx) O := (bmap_cd hcx hμx (fun x hx' => (hx x hx').1)).continuousOn
  have hcont : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ∀ ξ,
      ContinuousOn (fun x => Fw D F cx μx w x ξ) O := by
    intro w hw ξ
    by_cases hξ : ξ ∈ Sn k r
    · rw [Fw_mem hξ]
      have hn : (Matrix.of ξ.1 : B.Mat k r) ∈ B.GV k r := nset_gv hξ.1
      have hn' : (Matrix.of ξ.2 : B.Mat k r) ∈ B.GV k r := nset_gv hξ.2
      have hG := Formalism.FourierDecayAlt.P.B6.continuousOn_of_contDiffOn_group (Gw_ck hcF.1 hn' w hw)
      have hγ : ContinuousOn (fun x => (Matrix.of ξ.1 : B.Mat k r)⁻¹ * bmap k r cx μx x * Matrix.of ξ.2) O :=
        Formalism.FourierDecayAlt.P.B6.continuousOn_matrix_mul (Formalism.FourierDecayAlt.P.B6.continuousOn_matrix_mul continuousOn_const hbc)
          continuousOn_const
      exact (hG.comp hγ (fun x hxO => Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul
        (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hn) (hbm x hxO)) hn')).const_smul (psiN D ξ)
    · rw [Fw_not hξ]; exact continuousOn_const
  have hderiv : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length < m → ∀ x ∈ O, ∀ ξ,
      HasFDerivAt (fun y => Fw D F cx μx w y ξ)
        (∑ i, (aB k r cx μx i x).smulRight (Fw D F cx μx (i :: w) x ξ)) x := by
    intro w hw x hxO ξ
    by_cases hξ : ξ ∈ Sn k r
    · rw [Fw_mem hξ]
      have hn : (Matrix.of ξ.1 : B.Mat k r) ∈ B.GV k r := nset_gv hξ.1
      have hn' : (Matrix.of ξ.2 : B.Mat k r) ∈ B.GV k r := nset_gv hξ.2
      have hck : B.CkOn ((1 : ℕ) : ℕ∞) (B.GV k r) (Gw F ξ w) :=
        Formalism.FourierDecayAlt.P.B4.ckOn_mono (by omega) (Gw_ck hcF.1 hn' w hw.le)
      have h1 := (hasFDeriv_slice hO hcx hμx hx hck hn hn' hxO).const_smul (psiN D ξ)
      refine h1.congr_fderiv ?_
      rw [smul_sum_smulRight]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := congrFun (Fw_mem (D := D) (F := F) (cx := cx) (μx := μx) (w := i :: w) hξ) x
      rw [e]
      rfl
    · rw [Fw_not hξ]
      have : (∑ i, (aB k r cx μx i x).smulRight (Fw D F cx μx (i :: w) x ξ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have e := congrFun (Fw_not (D := D) (F := F) (cx := cx) (μx := μx) (w := i :: w) hξ) x
        rw [e]
        ext; simp
      rw [this]
      exact hasFDerivAt_const _ _

  set L : List (Formalism.FourierDecayAlt.P.Ux10.J k r) → (Fin d → ℝ) → (Wq →L[ℂ] Wp) :=
    fun w x => ∫ ξ, Fw D F cx μx w x ξ ∂(D.μN.prod D.μN) with hLdef
  have hΩK : ∀ x ∈ Ω, x ∈ Metric.closedBall x₀ δ := fun x hx' => Metric.ball_subset_closedBall hx'
  have hLc : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length ≤ m → ContinuousOn (L w) Ω := by
    intro w hw
    exact continuousOn_of_dominated (bound := beta0 M (Ap r A m))
      (fun x hxΩ => hmeas w hw x (hΩO hxΩ))
      (fun x hxΩ => Eventually.of_forall fun ξ => hbd w hw x (hΩK x hxΩ) ξ) hβ
      (Eventually.of_forall fun ξ => (hcont w hw ξ).mono hΩO)
  have hLd : ∀ w : List (Formalism.FourierDecayAlt.P.Ux10.J k r), w.length < m → ∀ Y ∈ Ω,
      HasFDerivAt (L w) (∑ i, (aB k r cx μx i Y).smulRight (L (i :: w) Y)) Y := by
    intro w hw Y hY
    have hYO : Y ∈ O := hΩO hY
    have hεp : 0 < δ - dist Y x₀ := by
      have := Metric.mem_ball.1 hY
      linarith
    have hsub : Metric.ball Y (δ - dist Y x₀) ⊆ Metric.closedBall x₀ δ := by
      intro y hy
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall]
      calc dist y x₀ ≤ dist y Y + dist Y x₀ := dist_triangle _ _ _
        _ ≤ δ := by linarith
    have hw1 : (∀ i : Formalism.FourierDecayAlt.P.Ux10.J k r, (i :: w).length ≤ m) := fun i => by simpa using hw
    have hint : ∀ i, Integrable (Fw D F cx μx (i :: w) Y) (D.μN.prod D.μN) := fun i =>
      hβ.mono' (hmeas (i :: w) (hw1 i) Y hYO)
        (Eventually.of_forall fun ξ => hbd (i :: w) (hw1 i) Y (hΩK Y hY) ξ)
    have hint' : ∀ i, Integrable (fun ξ => (aB k r cx μx i Y).smulRight (Fw D F cx μx (i :: w) Y ξ))
        (D.μN.prod D.μN) := fun i =>
      (ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) (Wq →L[ℂ] Wp) (aB k r cx μx i Y)).integrable_comp (hint i)
    have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := D.μN.prod D.μN)
      (F := fun y ξ => Fw D F cx μx w y ξ)
      (F' := fun y ξ => ∑ i, (aB k r cx μx i y).smulRight (Fw D F cx μx (i :: w) y ξ))
      (bound := fun ξ => Ba * beta0 M (Ap r A m) ξ) (Metric.ball_mem_nhds Y hεp)
      (by filter_upwards [hO.mem_nhds hYO] with y hy using hmeas w hw.le y hy)
      (hβ.mono' (hmeas w hw.le Y hYO) (Eventually.of_forall fun ξ => hbd w hw.le Y (hΩK Y hY) ξ))
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hint' i).aestronglyMeasurable)
      (Eventually.of_forall fun ξ y hy => by
        have hyK := hsub hy
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i, ‖(aB k r cx μx i y).smulRight (Fw D F cx μx (i :: w) y ξ)‖
            ≤ ∑ i, ‖aB k r cx μx i y‖ * beta0 M (Ap r A m) ξ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [ContinuousLinearMap.norm_smulRight_apply]
              exact mul_le_mul_of_nonneg_left (hbd (i :: w) (hw1 i) y hyK ξ) (norm_nonneg _)
          _ = (∑ i, ‖aB k r cx μx i y‖) * beta0 M (Ap r A m) ξ := by rw [Finset.sum_mul]
          _ ≤ Ba * beta0 M (Ap r A m) ξ := mul_le_mul_of_nonneg_right (hBa' y hyK) (hβ0 ξ))
      (hβ.const_mul Ba)
      (Eventually.of_forall fun ξ y hy => hderiv w hw y (hball (hsub hy)) ξ)
    refine key.congr_fderiv ?_
    rw [integral_finsetSum _ fun i _ => hint' i]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) (Wq →L[ℂ] Wp) (aB k r cx μx i Y)) (hint i)
  have hALd := Formalism.FourierDecayAlt.P.Ux10.ALd (Ω := Ω) Metric.isOpen_ball (fun i => aB k r cx μx i)
    (fun i => (aB_cd hO hcx hμx hx i).mono hΩO) m L hLc hLd
  refine ⟨Ω, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  refine (hALd.mono Set.inter_subset_right).congr fun x _ => ?_
  simp only [hLdef]
  rw [sliceR_eq]
  rfl
end Formalism.FourierDecayAlt.P.SliceLastLevel
