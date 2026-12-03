-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.local_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:10:28.368697+00:00
-- url     : https://prove2.me/submissions/2ed9ad74-80f1-4847-936e-354c4e1c915c

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_e3.hex_fe.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_hinvM
import Theorems.hex_7a.hex_3b.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_sgsP
import Theorems.hex_4c.hex_99.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_cd_sgsP
import Theorems.hex_06.hex_ef.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_ae_mem_good_set
import Theorems.hex_b6.hex_85.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_fR_loc
import Theorems.hex_45.hex_8b.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_SS_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_ab.hex_34.Thm_Formalism_FourierDecayAlt_P_PBI_continuous_gPoly
import Theorems.hex_58.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBI_gf_eq_gPoly
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_93.hex_8f.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_fibreProper
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (μ0 μ0' : Measure (Mt k r)) (hμ0 : B.IsHaarOn (C2.N0set k r Bs.z) μ0)
    (hμ0' : B.IsHaarOn (C2.N0set k r Bs.z') μ0') (sec : G.Mat (r + 1) → Mt k r) (hsec : PBI.IsSec Bs ν' m₀ sec)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (R : ℝ) (hR : ∀ g ∈ B.GV k r, F g ≠ 0 → B.gN g ≤ R)
    (Ft : Mt k r → (Wq →L[ℂ] Wp)) (hFt : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ft)
    (hFtF : ∀ x : Mt k r, Matrix.of x ∈ B.GV k r → Ft x = F (Matrix.of x)) (Z₀ : G.Mat (r + 1))
    (hZ₀ : 0 < PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z₀)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (PBI.phi0 Bs μ0 μ0' sec F) Z₀ := by
  have hstd : C2.Std k r Bs.z Bs.z' := ⟨Bs.k_pos, ⟨Bs.z_mem, Bs.T_pos⟩, ⟨Bs.z'_mem, Bs.T'_pos⟩⟩
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (G.Mat (r + 1)),
      Ω = {Z | 0 < PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z)} := ⟨_, rfl⟩
  have hΩ : IsOpen Ω := hΩdef ▸ isOpen_lt continuous_const (PBI.continuous_gPoly r _)
  have hZΩ : Z₀ ∈ Ω := hΩdef ▸ hZ₀
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hΩ Z₀ hZΩ
  have hδ : 0 < δ₀ / 2 := by positivity
  have hKΩ : closedBall Z₀ (δ₀ / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  have hsΩ : ball Z₀ (δ₀ / 2) ⊆ Ω := ball_subset_closedBall.trans hKΩ
  have hsecΩ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sec Ω := hΩdef ▸ hsec.1
  have hsecΩ' : ∀ Z ∈ Ω, Matrix.of (sec Z) ∈ B.GV k r ∧
      Zhat k r Bs.z Bs.z' (Matrix.of (sec Z)) = Matrix.of Z := fun Z hZ => by
    rw [hΩdef] at hZ
    exact ⟨(hsec.2 Z hZ).1, (hsec.2 Z hZ).2.1⟩
  have hcont : ContinuousOn (fun Z => (Matrix.of (sec Z) : B.Mat k r)) (closedBall Z₀ (δ₀ / 2)) :=
    hsecΩ.continuousOn.mono hKΩ
  obtain ⟨Kg, hKgdef⟩ : ∃ Kg : Set (B.Mat k r), Kg = (fun Z => (Matrix.of (sec Z) : B.Mat k r)) '' closedBall Z₀ (δ₀ / 2) :=
    ⟨_, rfl⟩
  have hKg : IsCompact Kg := hKgdef ▸ (isCompact_closedBall Z₀ (δ₀ / 2)).image_of_continuousOn hcont
  have hKpos : ∀ g ∈ Kg, C2.PosPt k r Bs.z Bs.z' g := by
    intro g hg
    rw [hKgdef] at hg
    obtain ⟨Z, hZ, rfl⟩ := hg
    obtain ⟨hgG, hZg⟩ := hsecΩ' Z (hKΩ hZ)
    refine ⟨hgG, ?_⟩
    have hZ' := hKΩ hZ
    rw [hΩdef] at hZ'
    rw [PBI.gf_eq_gPoly, hZg]
    exact hZ'
  obtain ⟨Rp, hRp⟩ := fibreProper Bs.z Bs.z' hstd Kg hKg hKpos R
  have hρ : 0 < max Rp 1 := lt_max_of_lt_right one_pos
  let φ : ContDiffBump (0 : B.SS k r) := ⟨max Rp 1, max Rp 1 + 1, hρ, by linarith⟩

  have hgs : ∀ (Z : G.Mat (r + 1)) (x : B.SS k r), Z ∈ ball Z₀ (δ₀ / 2) → x ∉ closedBall (0 : B.SS k r) (max Rp 1 + 1) →
      φ (-x) • Ft (sgsP (-x) (sec Z)) = 0 := by
    intro Z x _ hx
    have h0 : φ (-x) = 0 := by
      apply φ.zero_of_le_dist
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [dist_zero_right, norm_neg]
      exact hx.le
    rw [h0, zero_smul]
  have hgsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : G.Mat (r + 1) × B.SS k r => φ (-q.2) • Ft (sgsP (-q.2) (sec q.1))) (ball Z₀ (δ₀ / 2) ×ˢ univ) := by
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : G.Mat (r + 1) × B.SS k r => φ (-q.2) :=
      φ.contDiff.comp contDiff_snd.neg
    have hsec2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : G.Mat (r + 1) × B.SS k r => sec q.1)
        (ball Z₀ (δ₀ / 2) ×ˢ univ) :=
      hsecΩ.comp contDiff_fst.contDiffOn fun q hq => hsΩ hq.1
    have hpair : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : G.Mat (r + 1) × B.SS k r => (-q.2, sec q.1)) (ball Z₀ (δ₀ / 2) ×ˢ univ) :=
      contDiff_snd.neg.contDiffOn.prodMk hsec2
    have hin := (cd_sgsP (k := k) (r := r) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp_contDiffOn hpair
    have hfull := hφ.contDiffOn.smul (hFt.comp_contDiffOn hin)
    exact hfull.congr fun q _ => rfl
  have hconv := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := ⊤)
    (μ := (Bs.μW.prod μ0).prod (Bs.μW'.prod μ0'))
    (ContinuousLinearMap.restrictScalarsL ℂ (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp) ℝ ℝ)
    (s := ball Z₀ (δ₀ / 2)) (v := fun _ => (0 : B.SS k r)) contDiffOn_const (f := fR Bs)
    (g := fun Z x => φ (-x) • Ft (sgsP (-x) (sec Z))) (k := closedBall (0 : B.SS k r) (max Rp 1 + 1))
    isOpen_ball (isCompact_closedBall _ _) hgs (fR_loc Bs μ0 μ0' hμ0 hμ0') hgsm

  have hae := ae_mem_good_set Bs μ0 μ0' hμ0 hμ0'
  have heq : ∀ Z ∈ ball Z₀ (δ₀ / 2), PBI.phi0 Bs μ0 μ0' sec F Z =
      convolution (fR Bs) (fun x => φ (-x) • Ft (sgsP (-x) (sec Z)))
        (ContinuousLinearMap.restrictScalarsL ℂ (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp) ℝ ℝ)
        ((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0')) 0 := by
    intro Z hZ
    have hZΩ' := hsΩ hZ
    have hZpos : 0 < PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z) := by rw [hΩdef] at hZΩ'; exact hZΩ'
    obtain ⟨hgG, -⟩ := hsecΩ' Z hZΩ'
    have hgK : (Matrix.of (sec Z) : B.Mat k r) ∈ Kg := by
      rw [hKgdef]; exact ⟨Z, ball_subset_closedBall hZ, rfl⟩
    rw [PBI.phi0, if_pos hZpos, PBI.fibInt, convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hG1 : Matrix.of p.1.1 ∈ B.GV k r := h1.1
    have hG2 : Matrix.of p.1.2 ∈ B.GV k r := h2.1.1
    have hG3 : Matrix.of p.2.1 ∈ B.GV k r := h3.1
    have hG4 : Matrix.of p.2.2 ∈ B.GV k r := h4.1.1
    have hsg : Matrix.of (sgsP p (sec Z)) = B.sgs p (Matrix.of (sec Z)) := of_sgsP hG1 hG2 _
    have hsgG : B.sgs p (Matrix.of (sec Z)) ∈ B.GV k r := by
      unfold B.sgs
      exact GN.mul_mem (GN.mul_mem (GN.mul_mem (GN.mul_mem (GN.inv_mem hG1) (GN.inv_mem hG2)) hgG) hG4) hG3
    have hFt' : Ft (sgsP p (sec Z)) = F (B.sgs p (Matrix.of (sec Z))) := by
      rw [hFtF _ (hsg ▸ hsgG), hsg]
    have hinv' : Matrix.of (hinvM p.2.1) = (Matrix.of p.2.1)⁻¹ := of_hinvM hG3
    have hR' : (ContinuousLinearMap.restrictScalarsL ℂ (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp) ℝ ℝ) (fR Bs p)
        (φ (- (0 - p)) • Ft (sgsP (- (0 - p)) (sec Z))) =
        (Bs.π (Matrix.of p.1.1)).comp ((φ p • F (B.sgs p (Matrix.of (sec Z)))).comp
          (Bs.π' (Matrix.of p.2.1)⁻¹)) := by
      rw [zero_sub, neg_neg, hFt', ← hinv']
      rfl
    rw [hR']
    by_cases hF0 : F (B.sgs p (Matrix.of (sec Z))) = 0
    · simp [B.rho, hF0]
    · have hb : B.gN ((Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * Matrix.of (sec Z) * Matrix.of p.2.2 *
          Matrix.of p.2.1) ≤ R := hR _ hsgG hF0
      obtain ⟨b1, b2, b3, b4⟩ := hRp _ hgK _ h1 _ h2 _ h3 _ h4 hb
      have hpn : ‖p‖ ≤ max Rp 1 :=
        norm_SS_le p _ (b1.trans (le_max_left _ _)) (b2.trans (le_max_left _ _))
          (b3.trans (le_max_left _ _)) (b4.trans (le_max_left _ _))
      have hφ1 : φ p = 1 := φ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hpn)
      rw [hφ1, one_smul]
      rfl
  exact (hconv.congr heq).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
