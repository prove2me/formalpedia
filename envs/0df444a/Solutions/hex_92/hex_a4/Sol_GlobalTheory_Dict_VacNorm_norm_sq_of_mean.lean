-- Prove2me | solution 1 for GlobalTheory.Dict.VacNorm.norm_sq_of_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:53.695596+00:00
-- url     : https://prove2.me/submissions/aefe4189-e77f-4ed2-9f83-1696a7cae46a

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Theorems.hex_df.hex_97.Thm_GlobalTheory_Dict_VacNorm_re_dot
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_Dict_VacNorm_re_dot_star
import Theorems.hex_92.hex_f5.Thm_GlobalTheory_Dict_VacNorm_re_dot_star_comm
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_33.hex_9a.Thm_GlobalTheory_ThetaMean_exists_fundamentalDomain_mean_norm_sq_thetaChar
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
namespace GlobalTheory.Dict.VacNorm
theorem _root_.solution {τ h : Matrix (Fin g) (Fin g) ℂ} {c₁ c₂ : Fin g → ℂ} {A : AddSubgroup (Fin g → ℂ)}
    (hτ : τ ∈ SW.Siegel (Fin g)) (hh : IsUnit h.det) (h₁ : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2)
    (h₂ : ∀ i, c₂ i = 0 ∨ c₂ i = 1 / 2)
    (hA : ∀ lam, lam ∈ A ↔ ∃ m n : Fin g → ℤ, h *ᵥ lam = (fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ)))
    {H : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hH : ∀ z w, H z w = (h *ᵥ z) ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ star (h *ᵥ w))
    {θ : (Fin g → ℂ) → ℂ} {a : ℂ}
    (ha : ∀ z, θ z = a * (cexp (Real.pi / 2 * ((h *ᵥ z) ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ
      (h *ᵥ z))) * thetaChar τ c₁ c₂ (h *ᵥ z)))
    (hper : ∀ p ∈ A, ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ z,
      ε * (cexp (-(((1 : ℕ) : ℂ) * Real.pi * H (z + (1 / 2 : ℂ) • p) p)) * θ (z + p)) = θ z)
    {Fd : Set (Fin g → ℂ)} (hFd : MeasureTheory.IsAddFundamentalDomain A Fd MeasureTheory.volume)
    (hm : (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (H z z).re)) / (MeasureTheory.volume Fd).toReal = 1) :
    ‖a‖ ^ 2 = Real.sqrt (2 ^ g * (τ.map Complex.im).det) := by
  obtain ⟨Fd', hFd', hm'⟩ := GlobalTheory.ThetaMean.exists_fundamentalDomain_mean_norm_sq_thetaChar
    g τ h c₁ c₂ A hτ.1 hτ.2 hh h₁ h₂ hA
  haveI : Countable A := by
    have : (A : Set (Fin g → ℂ)) ⊆ Set.range fun p : (Fin g → ℤ) × (Fin g → ℤ) =>
        h⁻¹ *ᵥ ((fun i => (p.1 i : ℂ)) + τ *ᵥ (fun i => (p.2 i : ℂ))) := by
      intro lam hl
      obtain ⟨m, n, e⟩ := (hA lam).1 hl
      exact ⟨(m, n), by simp only [← e, mulVec_mulVec, nonsing_inv_mul _ hh, one_mulVec]⟩
    exact ((Set.countable_range _).mono this).to_subtype
  have hY : ((τ.map Complex.im)⁻¹).IsSymm := by
    have := hτ.2.inv.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hinv : ∀ (p : A) z, ‖θ (p +ᵥ z)‖ ^ 2 * Real.exp (-Real.pi * (H (p +ᵥ z) (p +ᵥ z)).re) =
      ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (H z z).re) := by
    intro p z
    obtain ⟨ε, hε, hp⟩ := hper p p.2
    change ‖θ (p + z)‖ ^ 2 * Real.exp (-Real.pi * (H (p + z) (p + z)).re) = _
    rw [← hp z, add_comm (p : Fin g → ℂ) z, norm_mul, norm_mul, hε, _root_.one_mul, mul_pow, Complex.norm_exp,
      ← Real.exp_nat_mul, mul_comm (Real.exp _), _root_.mul_assoc, ← Real.exp_add]
    congr 2
    have e1 : (H (z + p) (z + p)).re = (H z z).re + 2 * (H z p).re + (H p p).re := by
      have := re_dot_star_comm hY (h *ᵥ z) (h *ᵥ p)
      simp only [hH, mulVec_add, star_add, add_dotProduct, dotProduct_add, add_re]
      linarith
    have e2 : H (z + (1 / 2 : ℂ) • (p : Fin g → ℂ)) p = H z p + (1 / 2 : ℝ) * H p p := by
      simp only [hH, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
      push_cast; ring
    rw [e1, e2]
    simp only [Nat.cast_one, _root_.one_mul, neg_re, re_ofReal_mul, add_re]
    push_cast; ring
  rw [hFd.setIntegral_eq hFd' hinv, hFd.measure_eq hFd'] at hm
  have hint : ∀ z, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (H z z).re) = ‖a‖ ^ 2 *
      (‖thetaChar τ c₁ c₂ (h *ᵥ z)‖ ^ 2 * Real.exp (-2 * Real.pi * ((fun i => ((h *ᵥ z) i).im) ⬝ᵥ
        (((τ.map Complex.im)⁻¹) *ᵥ fun i => ((h *ᵥ z) i).im)))) := by
    intro z
    rw [ha, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul, _root_.mul_assoc,
      mul_comm (Real.exp _), _root_.mul_assoc, ← Real.exp_add]
    congr 3
    have : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hH, this, re_ofReal_mul, re_dot, re_dot_star]
    push_cast; ring
  simp only [hint] at hm
  rw [MeasureTheory.integral_const_mul, mul_div_assoc, hm'] at hm
  have hpos : 0 < Real.sqrt (2 ^ g * (τ.map Complex.im).det) :=
    Real.sqrt_pos.2 (mul_pos (by positivity) hτ.2.det_pos)
  rwa [mul_inv_eq_one₀ hpos.ne'] at hm
end GlobalTheory.Dict.VacNorm
