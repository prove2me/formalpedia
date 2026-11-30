-- Prove2me | solution 1 for GlobalTheory.ThFr.exists_unip_coper_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:56:25.18016+00:00
-- url     : https://prove2.me/submissions/2682a361-0fbd-4f58-b34e-fc132f58a9db

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_c9.hex_f2.Thm_GlobalTheory_ThFr_exists_block
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_PerMove_hermC_col_mul
import Theorems.hex_29.hex_2c.Thm_GlobalTheory_ThFr_coper_of_le
import Theorems.hex_08.hex_82.Thm_GlobalTheory_ThFr_coper_of_lt
import Theorems.hex_a8.hex_c4.Thm_GlobalTheory_ThFr_mat_unip_neg_mul
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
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
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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



set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X} {ξ : Fin r → E}
namespace GlobalTheory.ThFr
theorem _root_.solution (hξ : herm X.Gm ξ ξ = 0) {x : Frame X.Ψ r}
    (hx : ∀ τ, (mat x τ).det ≠ 0) (h₁ : ∀ τ, perLt X x ξ τ ≠ 0) (h₂ : ∀ τ, perGe X x ξ τ ≠ 0) :
    ∃ K, coper X (rmul x (unip X K)) ξ = 0 := by
  have h (τ : X.Ψ) : ∃ K : Fin r → Fin r → ℂ,
      (∀ a : Fin r, ∑ c : Fin r, (if X.p0 ≤ (c : ℕ) then
        K a c * ((mat x τ)⁻¹ *ᵥ Data.emb τ.1 ξ) c else 0) = ((mat x τ)⁻¹ *ᵥ Data.emb τ.1 ξ) a) ∧
      ∀ c : Fin r, ∑ a : Fin r, (if (a : ℕ) < X.p0 then
        K a c * hermC τ.1 X.Gm (FD.col (mat x τ) a) (Data.emb τ.1 ξ) else 0) =
        -hermC τ.1 X.Gm (FD.col (mat x τ) c) (Data.emb τ.1 ξ) := by
    obtain ⟨⟨σ, a⟩, ha⟩ := Function.ne_iff.1 (h₁ τ)
    obtain ⟨⟨ρ, c⟩, hc⟩ := Function.ne_iff.1 (h₂ τ)
    simp only [perLt, perGe, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at ha hc
    obtain ⟨⟨rfl, ha⟩, ha'⟩ := ha
    obtain ⟨⟨rfl, hc⟩, hc'⟩ := hc
    rw [per_of_lt X _ _ _ ha] at ha'
    rw [per_of_le X _ _ _ hc] at hc'
    refine exists_block X.p0 _ _ ?_ ha hc ha' hc'
    rw [← hermC_eq_sum_col _ _ (hx _), hermC_emb, hξ, map_zero]
  choose K hK hK' using h
  refine ⟨K, funext fun ⟨τ, a⟩ => ?_⟩
  have hm : mat (rmul x (unip X K)) τ = mat x τ * mat (unip X K) τ := rfl
  rcases lt_or_ge (a : ℕ) X.p0 with ha | ha
  · rw [coper_of_lt X _ _ _ ha, hm, Matrix.mul_inv_rev, inv_eq_left_inv (mat_unip_neg_mul X K τ),
      ← mulVec_mulVec]
    refine mul_eq_zero_of_right _ ?_
    have h := hK τ a
    generalize (mat x τ)⁻¹ *ᵥ Data.emb τ.1 ξ = w at h
    have h1 : w a = ∑ c, if a = c then w c else 0 := by simp
    have h2 := sub_eq_zero.2 (h1.symm.trans h.symm)
    rw [← Finset.sum_sub_distrib] at h2
    refine (Finset.sum_congr rfl fun c _ => ?_).trans h2
    simp only [mat, of_apply, unip, ha, true_and, Pi.neg_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  · rw [coper_of_le X _ _ _ ha, hm, PerMove.hermC_col_mul, Pi.zero_apply, neg_eq_zero]
    refine mul_eq_zero_of_right _ ?_
    have h := hK' τ a
    have h1 : hermC τ.1 X.Gm (FD.col (mat x τ) a) (Data.emb τ.1 ξ) = ∑ c, if c = a then
      hermC τ.1 X.Gm (FD.col (mat x τ) c) (Data.emb τ.1 ξ) else 0 := by simp
    have h2 := add_eq_zero_iff_eq_neg.2 (h.trans (congrArg Neg.neg h1))
    rw [← Finset.sum_add_distrib] at h2
    refine (Finset.sum_congr rfl fun c _ => ?_).trans h2
    simp only [mat, of_apply, unip, ha, and_true, Fin.ext_iff]
    split_ifs <;> first | omega | simp
end GlobalTheory.ThFr
