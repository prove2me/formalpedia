-- Prove2me | solution 1 for GlobalTheory.lowest_weight_function_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:30.72241+00:00
-- url     : https://prove2.me/submissions/160f5d76-98e6-42f9-a026-9b1cee630856

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
import Theorems.hex_25.hex_4d.Thm_GlobalTheory_LowestBound_minorProd_scale
import Theorems.hex_bc.hex_69.Thm_GlobalTheory_LowestBound_lminor_diagonal_mul
import Theorems.hex_d0.hex_22.Thm_GlobalTheory_LowestBound_extendByZero_antitone_off_break
import Theorems.hex_e8.hex_39.Thm_GlobalTheory_LowestBound_norm_minorProd_le
import Theorems.hex_7c.hex_56.Thm_GlobalTheory_LowestBound_differentiable_lminor
import Theorems.hex_04.hex_21.Thm_GlobalTheory_LowestBound_differentiableAt_prod
import Theorems.hex_f7.hex_44.Thm_GlobalTheory_FramePotential_lminor_mul_upper
import Theorems.hex_0d.hex_d0.Thm_GlobalTheory_ThFr_wtOf_isDominant
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_b7.hex_d4.Thm_GlobalTheory_Up_lminor_inv_mul_ne_zero
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_lowest_weight_function_mul_eq
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_d3.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_mem_dom_of_gramPos
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_52.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_lminor_one
import Theorems.hex_51.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bdiag_ne
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
import Theorems.hex_52.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_upper_of_bor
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (q0 : ℕ) (hr : X.p0 + q0 = r) (n : ℕ) (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (x₀ : Frame X.Ψ r), Even n → (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x₀ τ) = sgnM X) → ∀ f : Frame X.Ψ r → ℂ, DifferentiableOn ℂ f X.dom → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, f (rmul x b) = bchar (wtOf X hr c c' n) b * f x) → (∀ t : X.Ψ → Fin r → ℂ, (∀ τ i, ‖t τ i‖ = 1) → ∀ x ∈ X.dom, f (X.lmulC (fun τ => mat x₀ τ * Matrix.diagonal (t τ) * (mat x₀ τ)⁻¹) x) = (∏ τ, ∏ i, t τ i ^ wtOf X hr c c' n τ i) * f x) → ∀ x : Frame X.Ψ r, (∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X) → ‖f x‖ * ∏ τ, ‖lminor ((mat x₀ τ)⁻¹ * mat x τ) ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩‖ ^ n ≤ ‖f x₀‖ := by
  intro E _ _ _ r X q0 hr n c c' x₀ hn hx₀ f hf hB hT x hx
  have hdom : ∀ {y : Frame X.Ψ r}, AR.Up.IsOrth X y → y ∈ X.dom := by
    intro y ho
    refine AR.Up.ExF.mem_dom_of_gramPos X fun τ => ⟨AR.Up.ExF.det_ne_of_orth X ho τ, ?_⟩
    have e : X.gramPos y τ = 1 := by
      ext a b
      simp only [Data.gramPos, ho τ, Matrix.submatrix_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Fin.castLE_inj]
      split_ifs <;> simp [sgn]
    rw [e]; exact Matrix.PosDef.one
  have h₀ : x₀ ∈ X.dom := hdom hx₀
  have hu : ∀ τ, IsUnit (mat x₀ τ).det := fun τ => isUnit_iff_ne_zero.2 (h₀ τ).1
  set la := wtOf X hr c c' n with hla
  have hd : X.IsDominant la := wtOf_isDominant X hr c c' n
  set m : Frame X.Ψ r → ℂ :=
    fun y => ∏ τ, LowestBound.minorProd (la τ) ((mat x₀ τ)⁻¹ * mat y τ) with hm
  have hm0 : m x₀ = 1 := by
    refine Finset.prod_eq_one fun τ _ => Finset.prod_eq_one fun k _ => ?_
    rw [Matrix.nonsing_inv_mul _ (hu τ), AR.Up.LUPf.lminor_one, _root_.one_zpow]
  have hmd : DifferentiableOn ℂ m X.dom := by
    intro y hy
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [hm, LowestBound.minorProd]
    refine LowestBound.differentiableAt_prod _ fun τ _ =>
      LowestBound.differentiableAt_prod _ fun k _ => ?_
    refine (LowestBound.differentiable_lminor _ τ _ y).zpow ?_
    by_cases hk : (k : ℕ) + 1 = X.p0
    · left
      have : k.succ = ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ := Fin.ext hk
      rw [this]
      exact Up.lminor_inv_mul_ne_zero hx₀ hy τ
    by_cases hk' : (k : ℕ) + 1 = r
    · left
      have : k.succ = Fin.last r := Fin.ext hk'
      rw [this]
      change ((mat x₀ τ)⁻¹ * mat y τ).det ≠ 0
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero (h₀ τ).1) (hy τ).1
    · right
      exact LowestBound.extendByZero_antitone_off_break _ (hd τ).1 (hd τ).2.1 (by have := k.isLt; omega) hk
  have key := lowest_weight_function_mul_eq X la x₀ hx₀ h₀ f m hf hmd hB (fun y _ b hb => ?_) hT
    (fun t ht y _ => ?_) x (hdom hx)
  · rw [hm0, mul_one] at key
    rw [key, norm_mul, mul_right_comm]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [hm, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one (fun τ _ => by positivity) fun τ _ => ?_
    refine LowestBound.norm_minorProd_le X.p0_le (la τ) n (hd τ).1 (hd τ).2.1 (fun i j hi hj => ?_)
      _ ?_
    · obtain ⟨i | i, rfl⟩ := (rowIdx hr).surjective i <;>
        obtain ⟨j | j, rfl⟩ := (rowIdx hr).surjective j <;>
        have hi' := i.isLt <;> have hj' := j.isLt <;>
        simp only [rowIdx_inl, rowIdx_inr, hla, wtOf_inl, wtOf_inr] at hi hj ⊢ <;>
        obtain ⟨s, rfl⟩ := hn <;> omega
    · have e := FrameDegreeData.gram_mul τ.1 X.Gm (mat x₀ τ) ((mat x₀ τ)⁻¹ * mat x τ)
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hu τ), hx τ, hx₀ τ] at e
      exact e.symm
  · simp only [hm, bchar]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    refine LowestBound.minorProd_scale _ _ _ (fun i => b τ i i) (FrameDegreeData.bdiag_ne X hb τ) fun k => ?_
    change lminor ((mat x₀ τ)⁻¹ * (mat y τ * mat b τ)) k = _
    rw [← Matrix.mul_assoc, FramePotential.lminor_mul_upper _ (FrameDegreeData.upper_of_bor X hb τ)]
    rfl
  · simp only [hm]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    refine LowestBound.minorProd_scale _ _ _ (t τ)
      (fun i => norm_ne_zero_iff.1 (by rw [ht τ i]; exact one_ne_zero)) fun k => ?_
    change lminor ((mat x₀ τ)⁻¹ * (mat x₀ τ * Matrix.diagonal (t τ) * (mat x₀ τ)⁻¹ * mat y τ)) k = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (hu τ),
      LowestBound.lminor_diagonal_mul]
end GlobalTheory
