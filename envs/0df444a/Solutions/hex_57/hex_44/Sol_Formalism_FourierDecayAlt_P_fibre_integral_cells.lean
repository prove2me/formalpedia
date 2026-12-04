-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fibre_integral_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:41.182132+00:00
-- url     : https://prove2.me/submissions/9a4a9699-604e-41a4-8572-a382a6cfd5ab

import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_f3.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreIntegralCells
import Theorems.hex_84.hex_0b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FK_gPoly_of
import Theorems.hex_29.hex_d0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FK_gPoly_LU
import Theorems.hex_97.hex_72.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FK_gPoly_pt
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_3f.hex_f0.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_exE
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_df.hex_8d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_n_in_S
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_e8.hex_69.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_CV_orbJConv_cpt
import Theorems.hex_f2.hex_1d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FB_fib_indep
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_91.hex_b0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_lowPH_UT
import Theorems.hex_fb.hex_df.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_orb_int
import Theorems.hex_b1.hex_68.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OJ_cell_int
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_c5.hex_b3.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_phiTopCoords
import Theorems.hex_94.hex_c8.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_splitUT
import Theorems.hex_46.hex_bb.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_disintN
import Theorems.hex_be.hex_8e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_exists_haar_stabilizer
import Theorems.hex_b0.hex_38.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_phiTopCoords
import Theorems.hex_a1.hex_d7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_splitUT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_8b.hex_e4.Thm_Formalism_FourierDecayAlt_P_c2_tau_mem
import Theorems.hex_ca.hex_3c.Thm_Formalism_FourierDecayAlt_P_isotropic_vectors_linear_indep
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_6d.hex_73.Thm_Formalism_FourierDecayAlt_P_relevant_points_holds
import Theorems.hex_ad.hex_11.Thm_Formalism_FourierDecayAlt_P_zhat_equivalence
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.FibIntCells := by
  intro Wp Wq _ _ _ _ _ _ P p
  set S := p.T.base with hS
  have hz : C2.StdZ P.k P.r S.z := ⟨S.z_mem, S.T_pos⟩
  have hz' : C2.StdZ P.k P.r S.z' := ⟨S.z'_mem, S.T'_pos⟩
  obtain ⟨μ0, hμ0⟩ := exists_haar_stabilizer P.k P.r S.z hz
  obtain ⟨μ0', hμ0'⟩ := exists_haar_stabilizer P.k P.r S.z' hz'
  obtain ⟨c1, hc1, hN1⟩ := disintN P.k P.r S.z hz μ0 S.μN hμ0 S.haarN
  obtain ⟨c2, hc2, hN2⟩ := disintN P.k P.r S.z' hz' μ0' S.μN hμ0' S.haarN
  refine ⟨μ0, μ0', (((c1 * c2 : NNReal) : ℝ) : ℂ), hμ0, hμ0', ?_⟩
  intro sec hsec F hF a σ d ha hm
  obtain ⟨hw, hd0⟩ := Dx2.VV.ptMatN_monoP' a (P.r + 1) ha.2 ha.1
  set w := ha.2 ▸ D.ptPerm a with hwdef
  set d0 := ha.2 ▸ D.ptDiag a with hd0def
  obtain ⟨e, hemp, he⟩ := splitUT (P.r + 1) w
  have hPT := phiTopCoords (P.r + 1) σ w d d0 (Wq →L[ℂ] Wp)
    ((((c1 * c2 : NNReal) : ℝ) : ℂ) • PBI.phi0 S μ0 μ0' sec F) hd0 (hm.trans hw)
  rw [hPT]
  set TT := Tz P.k P.r S.z * Tz P.k P.r S.z' with hTT
  have hgP : ∀ Y : (C2.LPidx w → ℂ) × (G.UT (P.r + 1) → ℂ),
      PBI.gPoly TT (lowP w Y.1 * C2.monoP w d0 * G.upper Y.2) = D.ptG TT P.r a := by
    intro Y
    rw [FK.gPoly_LU TT (UC.lowerUnipotent_mem w Y.1).1 (UC.upper_mem Y.2), ← hw, FK.gPoly_pt]
  show D.vecV S p.ν' p.m₀ F a = _
  by_cases hG : 0 < D.ptG TT P.r a
  · obtain ⟨σ0, hE⟩ := Dx2.VV.exE S p.ν' p.m₀ p.hF a ha hG
    have hγe := hE.1
    have hZe := hE.2.1
    have hDe := hE.2.2.1
    set γ0 := p.m₀ * σ0 with hγ0
    have hV := isotropic_vectors_linear_indep P.k P.r Wp Wq S p.ν' p.m₀ F a ha γ0 p.hF hG hγe hZe hDe
    rw [hV]
    have hZw : Zhat P.k P.r S.z S.z' γ0 = C2.monoP w d0 := hZe.trans hw
    have hpos : 0 < Gf P.k P.r S.z S.z' γ0 := by
      rw [← ptG_spec P.k P.r S.z S.z' a _ ha hZe]; exact hG
    have hrel := relevant_points_holds P.k P.r Wp Wq S a γ0 ha hγe hZe
    obtain ⟨θ1, hθ1, hint1⟩ := CV.orbJConv_cpt S γ0 w d0 F hγe hrel hd0 hZw hpos hF
    have hex : ∃ θ, D.IsNormCut S γ0 (D.muR S γ0 w) θ ∧
        Integrable (fun q => θ q • D.orbIntegrand S γ0 F q) S.μSS := ⟨θ1, hθ1, hint1⟩
    unfold D.orbJ
    rw [dif_pos hex]
    obtain ⟨hθ, hint⟩ := hex.choose_spec
    obtain ⟨hI, hEq⟩ := OG.orb_int S hγe hd0 hZw hpos hrel e hemp he hμ0 hμ0' hc1 hc2 hN1 hN2 F _ hθ hint
    rw [hEq, OJ.cell_int S γ0 w hμ0 hμ0' F hI, RCLike.real_smul_eq_coe_smul (K := ℂ), ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    simp only [Pi.smul_apply]
    rw [smul_comm]
    congr 2
    have hZp : 0 < PBI.gPoly TT (Matrix.of (Matrix.of.symm (lowP w Y.1 * C2.monoP w d0 * G.upper Y.2) :
        G.Mat (P.r + 1))) := by
      rw [FK.gPoly_of, hgP Y]; exact hG
    unfold PBI.phi0
    rw [if_pos hZp]
    obtain ⟨hsG, hsZ, hsD⟩ := hsec.2 _ hZp
    have hv := lowPH_UT (w := w) Y.1
    have hu := UC.upper_mem Y.2
    have hZ1 : Zhat P.k P.r S.z S.z' ((C2.tauM P.k P.r S.z (lowP w Y.1)ᴴ)⁻¹ * γ0 *
        C2.tauM P.k P.r S.z' (G.upper Y.2)) = lowP w Y.1 * C2.monoP w d0 * G.upper Y.2 := by
      rw [Formalism.FourierDecayAlt.P.zhat_equivalence P.k P.r S.z S.z' hz hz' _ (A.n_in_S (A.tau_N hz hv)) _
          (A.n_in_S (A.tau_N hz' hu)) γ0,
        (Formalism.FourierDecayAlt.P.c2_tau_mem P.k P.r S.z hz _ hv).2.2, (Formalism.FourierDecayAlt.P.c2_tau_mem P.k P.r S.z' hz' _ hu).2.2,
        Matrix.conjTranspose_conjTranspose, hZw]
    symm
    exact FB.fib_indep S p.ν' p.m₀ p.hF a ha hG hE hμ0 hμ0' F hv hu hsG (hsZ.trans hZ1.symm) hsD
  · have h0 : D.vecV S p.ν' p.m₀ F a = 0 := by
      unfold D.vecV; rw [dif_neg (fun h => hG h.2)]
    rw [h0]
    symm
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Y => ?_)
    simp only [Pi.smul_apply, Pi.zero_apply]
    unfold PBI.phi0
    rw [if_neg (by rw [FK.gPoly_of, hgP Y]; exact hG), smul_zero, smul_zero]
end Formalism.FourierDecayAlt.P
