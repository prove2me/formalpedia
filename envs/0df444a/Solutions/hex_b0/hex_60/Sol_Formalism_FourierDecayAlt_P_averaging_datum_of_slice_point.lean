-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.averaging_datum_of_slice_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:25:55.7004+00:00
-- url     : https://prove2.me/submissions/453da7d5-74aa-470f-a216-3c4291c219cd

import Definitions.hex_9f.hex_6b.Def_Formalism_HermitianCurvature_OrbitalIntegralDiagonalSlice
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_6f.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityLemmaOfReductions
import Definitions.hex_78.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdOfLargeConstant
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
import Definitions.hex_f9.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerDensityOfAveraging
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Theorems.hex_0d.hex_1e.Thm_Formalism_FourierDecayAlt_P_mem_rootSet_iff_pow_eq
import Theorems.hex_77.hex_08.Thm_Formalism_FourierDecayAlt_P_germ_leading_term_root_sum
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6 Formalism.FourierDecayAlt.DensityAveraging Formalism.FourierDecayAlt.OrbitalSlices
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    {D : B.RealPlaceData k r Wp Wq} {F' : B.Mat k r → (Wq →L[ℂ] Wp)} {γ : B.Mat k r}
    {C₁ C₂ : ℕ} (hR : germDecayRateAt C₁ C₂) (S : SlicePt D F' γ) (hS : S.Good C₁ C₂) :
    ∃ T : AvgDatum D F' γ, MoreBlocks D F' γ → T.GermBound := by
  obtain ⟨A, K, kk, hA, hk, hDec, hL, hDg, hRel⟩ := hS
  unfold SlicePt.Decay at hDec
  unfold SlicePt.OrbitalIntegralLongElement at hL
  unfold SlicePt.OrbitalIntegralDiagonalSlice at hDg
  unfold SlicePt.DiagRel at hRel
  unfold germDecayRateAt at hR
  have hz₀ : S.z₀ ∈ G.rootSet (S.m + 2) ((-1) ^ (S.m + 3) * S.Dd) :=
    (mem_rootSet_iff_pow_eq (by omega)).mpr S.z₀_pow
  let R := G.rootSet (S.m + 2) ((-1) ^ (S.m + 3) * S.Dd)
  let e := R.equivFin
  have hm2 : ((S.m : ℂ) + 2) ≠ 0 := by
    have h : ((S.m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using h
  have hinj : Function.Injective (fun j : Fin R.card => ((S.m : ℂ) + 2) * (e.symm j : ℂ)) := by
    intro i j hij
    exact e.symm.injective.eq_iff.mp (Subtype.ext (mul_left_cancel₀ hm2 hij))
  have htie : ‖G.OmLong S.β (S.m + 1) S.Ψ (e.symm (e ⟨S.z₀, hz₀⟩) : ℂ)‖ = 0 → VanAt D F' γ := by
    intro h0
    rw [e.symm_apply_apply, norm_eq_zero] at h0
    unfold VanAt
    intro O
    rw [hL O]
    exact h0
  refine ⟨⟨Wq →L[ℂ] Wp, normSeminorm ℂ (Wq →L[ℂ] Wp), S.β, S.β_ne, R.card,
    fun j => ((S.m : ℂ) + 2) * (e.symm j : ℂ), hinj, fun j => G.OmLong S.β (S.m + 1) S.Ψ (e.symm j : ℂ),
    e ⟨S.z₀, hz₀⟩, htie⟩, ?_⟩
  · intro hMB
    unfold MoreBlocks at hMB
    unfold AvgDatum.GermBound
    dsimp only
    obtain ⟨Cst, hCst⟩ := hR S.m S.β S.β_ne {S.Dd} isCompact_singleton
      (fun h => S.Dd_ne (Set.mem_singleton_iff.mp h).symm)
    have hz0ne : S.z₀ ≠ 0 := by
      intro h
      have hp := S.z₀_pow
      rw [h, zero_pow (by omega)] at hp
      exact S.Dd_ne (by simpa using hp.symm)
    have hc0 : ((S.m : ℂ) + 2)⁻¹ * ((‖S.z₀‖ ^ ((S.m + 1) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hm2) (Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hz0ne) _).ne')
    refine ⟨Cst * K / ‖((S.m : ℂ) + 2)⁻¹ * ((‖S.z₀‖ ^ ((S.m + 1) ^ 2) : ℝ) : ℂ)‖, 2 / S.δ, fun x hx => ?_⟩
    have hδ := S.δ_pos
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
    have htδ : ‖x⁻¹‖ < S.δ := by
      rw [norm_inv, inv_lt_comm₀ hxpos hδ]
      calc S.δ⁻¹ < 2 / S.δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hδ]
        _ ≤ ‖x‖ := hx
    have hct : S.Dd * x ^ (S.m + 1) * x⁻¹ ^ (S.m + 1) = S.Dd := by
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
    have hblock : G.OmBlock S.β (S.m + 1) S.Ψ x⁻¹ (S.Dd * x ^ (S.m + 1)) = 0 := by
      obtain ⟨O, hO⟩ := hDg x⁻¹ _ (inv_ne_zero hx0) htδ hct
      obtain ⟨h1, h2, h3⟩ := hRel x⁻¹ _ (inv_ne_zero hx0) htδ hct
      have hv := hMB _ h1 h2 h3
      unfold VanAt at hv
      rw [← hO]
      exact hv O
    have hbound := hCst (Wq →L[ℂ] Wp) S.Ψ A K kk hA hk hDec x⁻¹ (S.Dd * x ^ (S.m + 1)) (inv_ne_zero hx0)
      (by rw [Set.mem_singleton_iff]; exact hct)
    unfold G.remainder at hbound
    rw [hblock, smul_zero, zero_sub, norm_neg, hct, germ_leading_term_root_sum S.β S.m S.Ψ x⁻¹ S.Dd S.z₀ S.z₀_pow,
      norm_smul, norm_inv x] at hbound
    have hsum : (∑ j : Fin R.card, G.psi S.β (((S.m : ℂ) + 2) * (e.symm j : ℂ) * x) •
        G.OmLong S.β (S.m + 1) S.Ψ (e.symm j : ℂ)) =
        ∑ z ∈ R, G.psi S.β (((S.m : ℂ) + 2) * z / x⁻¹) • G.OmLong S.β (S.m + 1) S.Ψ z := by
      rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_inv_eq_mul]
    change ‖(_ : Wq →L[ℂ] Wp)‖ ≤ _
    rw [hsum, div_div,
      le_div_iff₀ (mul_pos (norm_pos_iff.mpr hc0) hxpos)]
    have hb2 := mul_le_mul_of_nonneg_right hbound hxpos.le
    rw [mul_assoc (Cst * K), inv_mul_cancel₀ hxpos.ne', mul_one] at hb2
    linarith [hb2]
end Formalism.FourierDecayAlt.P
