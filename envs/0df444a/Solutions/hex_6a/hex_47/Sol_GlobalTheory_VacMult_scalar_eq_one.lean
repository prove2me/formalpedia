-- Prove2me | solution 1 for GlobalTheory.VacMult.scalar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:12:33.550572+00:00
-- url     : https://prove2.me/submissions/923c4bc3-4608-48bc-9b3b-3f7e80baeff1

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_65.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleIndicatorFunctions
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeDatumOfSelfDualLattice
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmUnitPowFourIdempotentModEight
import Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaSqTransformLevelEight
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RatioSqEqDetJAut
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_a4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumMultiplierTrivialPrincipalCongruence
import Theorems.hex_f6.hex_e4.Thm_GlobalTheory_VacMult_factor_ratio
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_ThetaRatio_exists_eq_halfVec
import Theorems.hex_5d.hex_8f.Thm_GlobalTheory_ThetaRatio_ratio_sq_eq_det_jAut
import Theorems.hex_66.hex_9b.Thm_GlobalTheory_ThetaRatio_thetaChar_ofRealVec
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_theta_sq_transform_level_eight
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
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
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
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
open GlobalTheory GlobalTheory.VacMult
open Complex Matrix NumberField
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.VacMult
theorem _root_.solution {g n : ℕ} (hn : Even n) (σ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hσ : σ ∈ Matrix.symplecticGroup (Fin g) ℤ)
    (h8 : ∀ i j, (8 : ℤ) ∣ σ (Sum.inl i) (Sum.inr j) ∧ (8 : ℤ) ∣ σ (Sum.inr i) (Sum.inl j))
    (hdet : (8 : ℤ) ∣ σ.toBlocks₂₂.det - 1) (c₁ c₂ : Fin g → ℂ) (h₁ : ∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2)
    (h₂ : ∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) (τ τ' h h' Q Q' : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ ∈ SiegelH (Fin g)) (hu : IsUnit h.det) (e₁ : τ' = spAct σ τ)
    (e₂ : h' = ((jAut σ τ)⁻¹)ᵀ * h) (e₃ : h.det = (jAut σ τ).det * h'.det) (C a : ℂ) (hC : C ≠ 0)
    (hz : ∀ z : Fin n → Fin g → ℂ,
      C * h.det ^ (n / 2) * ∏ k, (cexp (Real.pi / 2 * ((h *ᵥ z k) ⬝ᵥ Q *ᵥ (h *ᵥ z k))) *
        thetaChar τ c₁ c₂ (h *ᵥ z k)) =
      a * (C * h'.det ^ (n / 2) * ∏ k, (cexp (Real.pi / 2 * ((h' *ᵥ z k) ⬝ᵥ Q' *ᵥ (h' *ᵥ z k))) *
        thetaChar τ' c₁ c₂ (h' *ᵥ z k)))) : a = 1 := by
  rcases n with _ | k
  · simpa [hC] using (hz 0).symm
  have hχ : ((ZMod.χ₄ ((σ.toBlocks₂₂.det : ℤ) : ZMod 4) : ℤ) : ℂ) = 1 := by
    have h4 : ((4 : ℕ) : ℤ) ∣ σ.toBlocks₂₂.det - 1 := Dvd.dvd.trans (by norm_num) hdet
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h4
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at this
    rw [this, map_one, Int.cast_one]
  have hl := theta_sq_transform_level_eight g σ hσ h8
  rw [hχ] at hl
  obtain ⟨w₀, hw₀⟩ : ∃ w, thetaChar τ c₁ c₂ w ≠ 0 := by
    obtain ⟨m, rfl⟩ := ThetaRatio.exists_eq_halfVec h₁
    obtain ⟨m', rfl⟩ := ThetaRatio.exists_eq_halfVec h₂
    by_contra hc
    push_neg at hc
    refine theta_ne_zero hτ (halfVec m) (halfVec m') (funext fun w => ?_)
    have := hc w
    rw [ThetaRatio.thetaChar_ofRealVec] at this
    exact this
  have hi : ∀ w, h *ᵥ (h⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hi' : ∀ w, h' *ᵥ (h⁻¹ *ᵥ w) = zAct σ τ w := fun w => by
    rw [e₂, ← mulVec_mulVec, hi, zAct]
  obtain ⟨κ, hκ, hF, hA⟩ := factor_ratio
    (fun z => cexp (Real.pi / 2 * ((h *ᵥ z) ⬝ᵥ Q *ᵥ (h *ᵥ z))) * thetaChar τ c₁ c₂ (h *ᵥ z))
    (fun z => cexp (Real.pi / 2 * ((h' *ᵥ z) ⬝ᵥ Q' *ᵥ (h' *ᵥ z))) * thetaChar τ' c₁ c₂ (h' *ᵥ z))
    k (C * h.det ^ ((k + 1) / 2)) (a * (C * h'.det ^ ((k + 1) / 2)))
    (mul_ne_zero hC (pow_ne_zero _ hu.ne_zero)) (h⁻¹ *ᵥ w₀)
    (mul_ne_zero (Complex.exp_ne_zero _) (by rwa [hi])) (fun z => by rw [hz z, mul_assoc a])
  have hκ2 := ThetaRatio.ratio_sq_eq_det_jAut g σ hσ h8 hl c₁ c₂ h₁ h₂ τ hτ
    (fun w => cexp (Real.pi / 2 * (zAct σ τ w ⬝ᵥ Q' *ᵥ zAct σ τ w) - Real.pi / 2 * (w ⬝ᵥ Q *ᵥ w))) κ
    (by
      simp only [zAct, mulVec, dotProduct]
      fun_prop)
    (fun w => Complex.exp_ne_zero _) (by simp [zAct]) hκ (fun w => by
      have := hF (h⁻¹ *ᵥ w)
      simp only [hi, hi', e₁] at this
      rw [Complex.exp_sub, ← mul_div_assoc, div_eq_iff (Complex.exp_ne_zero _)]
      linear_combination this)
  obtain ⟨m, hm⟩ := hn
  have hm' : (k + 1) / 2 = m := by omega
  have h'0 : h'.det ≠ 0 := right_ne_zero_of_mul (e₃ ▸ hu.ne_zero)
  rw [hm', hm, e₃, ← hκ2, ← two_mul, pow_mul, mul_pow] at hA
  refine mul_right_cancel₀ (mul_ne_zero hC (mul_ne_zero (pow_ne_zero m h'0)
    (pow_ne_zero m (pow_ne_zero 2 hκ)))) ?_
  linear_combination -hA
end GlobalTheory.VacMult
