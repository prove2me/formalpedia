-- Prove2me | solution 1 for GlobalTheory.exists_net_of_thick_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:14:04.467299+00:00
-- url     : https://prove2.me/submissions/19c2c0e0-7b9e-4f15-be55-a09fd8b1e37d

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Theorems.hex_48.hex_8f.Thm_GlobalTheory_FiniteNet_norm_herm_le_of_ortho
import Theorems.hex_3e.hex_92.Thm_GlobalTheory_FrameNet_exists_frame_net
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_FrameNet_shortFrames_subset_dom
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_MajInv_gram_lact
import Theorems.hex_84.hex_58.Thm_GlobalTheory_MajInv_maj_lact
import Theorems.hex_d0.hex_9c.Thm_GlobalTheory_MajInv_maj_rmul
import Theorems.hex_4a.hex_ad.Thm_GlobalTheory_exists_finset_types_of_bounded_bases
import Theorems.hex_d5.hex_5f.Thm_GlobalTheory_exists_short_basis_at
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
import Theorems.hex_c9.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_FD_orthonormalFlagTranslate_holds
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open FiniteNet
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (X : DataX E r) {ε B η : ℝ} (hε : 0 < ε) (hB : 1 ≤ B)
    (hεB : (2 * fdeg E * r : ℝ) ^ 4 * dE E ^ 2 / (4 * ε) ≤ B) (hη0 : 0 < η) (hη : η ≤ 1) :
    ∃ N : Finset (Frame X.Ψ r), (∀ y ∈ N, y ∈ X.dom) ∧
      (∀ x ∈ X.dom, (∀ v ∈ X.L', v ≠ 0 → ε ≤ ∑ τ, X.maj x τ (Data.emb τ.1 v)) →
        ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ A : Frame X.Ψ r, X.IsOrtho (lact γ (rmul x b)) ∧
          rmul (lact γ (rmul x b)) A ∈ N ∧ ∀ τ a c, ‖A τ a c - (if a = c then 1 else 0)‖ ≤ η) ∧
      (N.card : ℝ) ≤ ((1 + 2 * B) ^ (2 * fdeg E * r ^ 2) *
          ((X.NA : ℝ) * X.NC * r * B) ^ (2 * fdeg E * r ^ 2) * (X.g : ℝ) ^ (2 * fdeg E * r ^ 2)) *
        Real.exp (2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log (6 * (r : ℝ) ^ 2 / η) +
          2 * (fdeg E : ℝ) * (r : ℝ) ^ 3 * Real.log (r * B)) := by
  classical
  obtain ⟨V, hV₁, hV₂, hV₃, -⟩ := exists_finset_types_of_bounded_bases X hB
  have hnet := fun v : V => FrameNet.exists_frame_net X.toData v.1 (hV₁ v.1 v.2).2.1
    (fun i k => X.L'_int _ ((hV₁ v.1 v.2).1 i) _ ((hV₁ v.1 v.2).1 k)) hB hη0 hη
  choose N hN₁ hN₂ hN₃ _ using hnet
  refine ⟨Finset.univ.biUnion N, fun y hy => ?_, fun x hx hmin => ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hy
    exact FrameNet.shortFrames_subset_dom X.toData _ B (hN₁ v hv)
  · obtain ⟨b, hb, ho⟩ := (orthonormalFlagTranslate_holds (E := E) r X.toData).1 x hx
    obtain ⟨v, hv₁, hv₂, hv₃⟩ := exists_short_basis_at X x hx ε hε hmin
    have hv₄ : ∀ i, ∑ τ, X.maj (rmul x b) τ (Data.emb τ.1 (v i)) ≤ B := fun i => by
      simp only [MajInv.maj_rmul X.toData hx hb]
      exact (hv₃ i).trans hεB
    obtain ⟨γ, hγ, w, hw, hvw⟩ := hV₂ v hv₁ hv₂ fun σ i k =>
      norm_herm_le_of_ortho X.toData ho (hv₄ i) (hv₄ k) σ
    have hγ' := X.Γ_stab _ (X.Γ.inv_mem hγ)
    have ho' : X.IsOrtho (lact γ⁻¹ (rmul x b)) := fun τ =>
      (MajInv.gram_lact X.toData hγ' _ τ).trans (ho τ)
    obtain ⟨A, hA₁, hA₂⟩ := hN₂ ⟨w, hw⟩ (lact γ⁻¹ (rmul x b)) ⟨ho', fun i => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_)) (hv₄ i)
      rw [← MajInv.maj_lact X.toData hγ' (rmul x b) τ]
      congr 1
      have h1 : w i = ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v i := by
        rw [hvw i, mulVec_mulVec, Units.inv_mul, one_mulVec]
      change Data.emb τ.1 (w i) = _
      rw [h1]
      funext a
      exact RingHom.map_mulVec τ.1 _ (v i) a⟩
    exact ⟨γ⁻¹, X.Γ.inv_mem hγ, b, hb, A, ho',
      Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_univ _, hA₁⟩, hA₂⟩
  · calc ((Finset.univ.biUnion N).card : ℝ) ≤ ∑ v, ((N v).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _v : V, _ := Finset.sum_le_sum fun v _ => hN₃ v
      _ = V.card * _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := mul_le_mul_of_nonneg_right hV₃ (Real.exp_pos _).le
end GlobalTheory
