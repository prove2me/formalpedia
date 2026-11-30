-- Prove2me | solution 1 for GlobalTheory.PeterssonRigid.rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:45.401979+00:00
-- url     : https://prove2.me/submissions/acef3acc-ffe9-42d5-8eee-954f9f0496c4

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
import Theorems.hex_ca.hex_51.Thm_GlobalTheory_PeterssonRigid_conjT_isHermitian
import Theorems.hex_5c.hex_5c.Thm_GlobalTheory_PeterssonRigid_det_conjT
import Theorems.hex_3e.hex_50.Thm_GlobalTheory_PeterssonRigid_conjT_mul
import Theorems.hex_9a.hex_37.Thm_GlobalTheory_PeterssonRigid_conjT_one
import Theorems.hex_21.hex_93.Thm_GlobalTheory_PeterssonRigid_conjT_cancel
import Theorems.hex_9f.hex_16.Thm_GlobalTheory_PeterssonRigid_gram_isHermitian
import Theorems.hex_90.hex_8f.Thm_GlobalTheory_PeterssonRigid_gram_zero_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_MajInv_gram_lact
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_PeterssonCompare_abs_psgn
import Theorems.hex_03.hex_a0.Thm_GlobalTheory_hermitian_eq_smul_of_const_on_unitary_orbit
import Theorems.hex_0f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_eq
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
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
import Theorems.hex_03.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_gram_isHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PeterssonRigid
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Comp : Type) (X : Comp → Data E r) (G : Type) [Group G] (Gi : Subgroup G) (dict : G → Σ k, Frame (X k).Ψ r) (ar : ∀ k, G → (X k).Ψ → Matrix (Fin r) (Fin r) ℂ) (J : ∀ k, (X k).Ψ → Matrix (Fin r) (Fin r) ℂ) (x0 : ∀ k, Frame (X k).Ψ r), (∀ k τ, (J k τ).IsHermitian ∧ (J k τ).det ≠ 0) → (∀ k (u : (X k).Ψ → Matrix (Fin r) (Fin r) ℂ), (∀ τ, (u τ)ᵀ * J k τ * (u τ).map (starRingEnd ℂ) = J k τ) → ∃ h ∈ Gi, ∀ τ, ar k h τ = u τ) → (∀ k, x0 k ∈ (X k).dom ∧ ∃ g, dict g = ⟨k, x0 k⟩) → (∀ g, ∀ h ∈ Gi, ∃ γ ∈ (X (dict g).1).Γ, dict (g * h) = ⟨(dict g).1, lact γ (rmul (dict g).2 fun τ => ((mat (x0 (dict g).1) τ)⁻¹ * ar (dict g).1 h τ * mat (x0 (dict g).1) τ : Matrix (Fin r) (Fin r) ℂ))⟩) → (∀ g, (dict g).2 ∈ (X (dict g).1).dom) → (∀ g τ i, ‖dmin (X (dict g).1).Gm (dict g).2 τ i‖ = 1) → (∀ k (τ : (X k).Ψ), ∃ t : ℝ, t ≠ 0 ∧ (X k).Gm.map τ.1 = (t : ℂ) • J k τ) ∧ ∀ g τ, gram τ.1 (X (dict g).1).Gm (mat (dict g).2 τ) = gram τ.1 (X (dict g).1).Gm (mat (x0 (dict g).1) τ) := by
  intro E _ _ _ r Comp X G _ Gi dict ar J x0 hJ hsurj hx0 hmul hdom hunit
  classical
  cases r with
  | zero => exact ⟨fun k τ => ⟨1, one_ne_zero, Subsingleton.elim _ _⟩, fun g τ => Subsingleton.elim _ _⟩
  | succ n =>
  have he : ∀ p : ℕ, (psgn p 1 : ℂ) ≠ 0 := by
    intro p h
    have ha := GlobalTheory.PeterssonCompare.abs_psgn p 1
    rw [Complex.ofReal_eq_zero.1 h] at ha
    norm_num at ha
  have h00 : ∀ g k x, dict g = ⟨k, x⟩ → ∀ τ : (X k).Ψ,
      gram τ.1 (X k).Gm (mat x τ) 0 0 = (psgn (X k).p0 1 : ℂ) := by
    intro g k x h τ
    have h1 := hdom g
    have h2 := hunit g
    rw [h] at h1 h2
    exact gram_zero_zero (X k) h1 τ (h2 τ)
  have key : ∀ g k x, dict g = ⟨k, x⟩ → ∀ τ : (X k).Ψ, ∃ t : ℝ, t ≠ 0 ∧
      gram τ.1 (X k).Gm (mat x τ) =
        (t : ℂ) • ((mat (x0 k) τ)ᵀ * J k τ * (mat (x0 k) τ).map (starRingEnd ℂ)) := by
    intro g k x h τ
    have hd : (mat (x0 k) τ).det ≠ 0 := ((hx0 k).1 τ).1
    refine GlobalTheory.hermitian_eq_smul_of_const_on_unitary_orbit _ _ _ 0 _ (he (X k).p0) (gram_isHermitian _ _ _) (conjT_isHermitian (hJ k τ).1 _)
      (det_conjT (hJ k τ).2 hd) fun u hu => ?_
    obtain ⟨a, ha, har⟩ := hsurj k (Function.update (fun _ => 1) τ (mat (x0 k) τ * u * (mat (x0 k) τ)⁻¹)) (by
      intro σ
      by_cases hσ : σ = τ
      · subst hσ
        rw [Function.update_self, conjT_mul, conjT_mul, hu, conjT_cancel hd]
      · rw [Function.update_of_ne hσ, conjT_one])
    have hm := hmul g a ha
    rw [h] at hm
    obtain ⟨γ, hγ, hm⟩ := hm
    have h1 := h00 _ _ _ hm τ
    rw [MajInv.gram_lact _ ((X k).Γ_stab γ hγ)] at h1
    have e : mat (rmul x fun τ => ((mat (x0 k) τ)⁻¹ * ar k a τ * mat (x0 k) τ :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) τ = mat x τ * u := by
      show mat x τ * ((mat (x0 k) τ)⁻¹ * ar k a τ * mat (x0 k) τ) = _
      rw [har, Function.update_self, Matrix.mul_assoc (mat (x0 k) τ), Matrix.nonsing_inv_mul_cancel_left _ _ hd.isUnit,
        Matrix.nonsing_inv_mul_cancel_right _ _ hd.isUnit]
    dsimp only at h1
    rw [e, FrameDegreeData.gram_mul] at h1
    exact h1
  refine ⟨fun k τ => ?_, fun g τ => ?_⟩
  · obtain ⟨g, hg⟩ := (hx0 k).2
    obtain ⟨t, ht, h⟩ := key g k _ hg τ
    refine ⟨t, ht, ?_⟩
    have hd : (mat (x0 k) τ).det ≠ 0 := ((hx0 k).1 τ).1
    rw [← conjT_cancel hd ((X k).Gm.map τ.1), ← FrameDegreeData.gram_eq, h, Matrix.mul_smul, Matrix.smul_mul, conjT_cancel hd]
  · obtain ⟨g', hg'⟩ := (hx0 (dict g).1).2
    obtain ⟨t, -, h⟩ := key g _ _ rfl τ
    obtain ⟨t', -, h'⟩ := key g' _ _ hg' τ
    have a := h00 g _ _ rfl τ
    have a' := h00 g' _ _ hg' τ
    rw [h, Matrix.smul_apply, smul_eq_mul] at a
    rw [h', Matrix.smul_apply, smul_eq_mul] at a'
    have hb : ((mat (x0 (dict g).1) τ)ᵀ * J _ τ * (mat (x0 (dict g).1) τ).map (starRingEnd ℂ)) 0 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at a
      exact he _ a.symm
    rw [h, h', mul_right_cancel₀ hb (a.trans a'.symm)]
end GlobalTheory.PeterssonRigid
