-- Prove2me | solution 1 for GlobalTheory.Dict.VacForm.thA_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:51.150753+00:00
-- url     : https://prove2.me/submissions/625d6b34-6b2a-45d4-8300-752414260215

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_fe.hex_2a.Thm_GlobalTheory_Dict_VacForm_map_im_inv
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_Dict_VacForm_can_trans
import Theorems.hex_d2.hex_78.Thm_GlobalTheory_Dict_VacForm_hf_trans
import Theorems.hex_88.hex_d5.Thm_GlobalTheory_Dict_VacForm_can_smul
import Theorems.hex_10.hex_79.Thm_GlobalTheory_Dict_VacForm_eq_smul_chi
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Dict_VacForm_spB_mem
import Theorems.hex_e5.hex_73.Thm_GlobalTheory_Dict_VacForm_periods_spB
import Theorems.hex_3e.hex_62.Thm_GlobalTheory_Dict_VacForm_exists_half
import Theorems.hex_64.hex_d4.Thm_GlobalTheory_Dict_VacForm_thA_eq_can
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_Dict_VacForm_hx_eq_hf
import Theorems.hex_e5.hex_5f.Thm_GlobalTheory_Dict_VacForm_heis_fix
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_SW_CharLink_thS_chi
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_SW_UnAct_eq_of_thA_eq
import Theorems.hex_dc.hex_6d.Thm_GlobalTheory_SW_UnAct_exists_mem_dom
import Theorems.hex_35.hex_95.Thm_GlobalTheory_SW_UnAct_tauMat_mem
import Theorems.hex_72.hex_57.Thm_GlobalTheory_SW_exists_weil_of_symplectic
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
namespace GlobalTheory.Dict.VacForm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L : Lt E r, SelfD X L → ∀ v : TF n g, IsVac X bas w (tens (stdL E n) L) v → ∀ b : Fin g ⊕ Fin g → (Fin r → E), (∀ u, u ∈ L ↔ ∃ m : Fin g ⊕ Fin g → ℤ, u = ∑ j, m j • b j) → (∀ i j, EF X (b i) (b j) = -(omegaStd (Pi.single i 1) (Pi.single j 1) : ℤ)) → ∃ (c₁ c₂ : Fin g → ℂ) (C : ℂ), C ≠ 0 ∧ (∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) ∧ (∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) ∧ ∀ x ∈ X.dom, ∀ h τ : Matrix (Fin g) (Fin g) ℂ, h = (Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i)⁻¹ → τ = h * (Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i) → IsUnit h.det ∧ τ ∈ SW.Siegel (Fin g) ∧ (∀ z w' : Fin g → ℂ, hx X bas idx x z w' = (h *ᵥ z) ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ star (h *ᵥ w')) ∧ (∀ i, eps1 X w (b (Sum.inl i)) = cexp (2 * Real.pi * I * c₁ i) ∧ eps1 X w (b (Sum.inr i)) = cexp (2 * Real.pi * I * c₂ i)) ∧ ∀ z : Fin n → Fin g → ℂ, thA X bas idx v x z = C * h.det ^ (n / 2) * ∏ k, (cexp (Real.pi / 2 * ((h *ᵥ z k) ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ (h *ᵥ z k))) * thetaChar τ c₁ c₂ (h *ᵥ z k)) := by
  intro E _ _ _ r X g bas idx n hs hn w hw _ L hL v hv b hbL hb
  have hσ := spB_mem hs hb
  obtain ⟨ω, hω⟩ := exists_weil_of_symplectic (Fin n) (Fin g) (spB X bas b) (by simpa using hn) hσ
  obtain ⟨hψSB, hT, -⟩ := hω v hv.1
  have hbmem : ∀ j, b j ∈ L := fun j =>
    (hbL (b j)).2 ⟨Pi.single j 1, by simp [Pi.single_apply, ite_smul]⟩
  choose c₁ hc₁ he₁ using fun i => exists_half hw hL (hbmem (Sum.inl i))
  choose c₂ hc₂ he₂ using fun i => exists_half hw hL (hbmem (Sum.inr i))
  obtain ⟨x₀, hx₀⟩ := UnAct.exists_mem_dom X
  obtain ⟨hh₀, hτ₀, hh₀', hτ₀', hcol₀⟩ := periods_spB idx hs hb hx₀ rfl rfl
  have e1₀ := (show can (Matrix.of fun i k => pv X idx x₀ (b (Sum.inl k)) i)⁻¹
      ((Matrix.of fun i k => pv X idx x₀ (b (Sum.inl k)) i)⁻¹ *
        Matrix.of fun i k => pv X idx x₀ (b (Sum.inr k)) i) (ω v) = thA X bas idx v x₀ by
    rw [thA_eq_can, hτ₀', hh₀', can_trans hσ hT (UnAct.tauMat_mem (idx := idx) hs hx₀)])
  have e2₀ := (show hf (Matrix.of fun i k => pv X idx x₀ (b (Sum.inl k)) i)⁻¹
      ((Matrix.of fun i k => pv X idx x₀ (b (Sum.inl k)) i)⁻¹ *
        Matrix.of fun i k => pv X idx x₀ (b (Sum.inr k)) i) = Dict.hx X bas idx x₀ by
    rw [hx_eq_hf, hτ₀', hh₀', hf_trans hσ (UnAct.tauMat_mem (idx := idx) hs hx₀)])
  have qs : ∀ (k : Fin n) (i : Fin g), qv ((Matrix.single k i (1 : ℚ)) k) = Pi.single i 1 := by
    intro k i; funext j
    by_cases hij : j = i
    · subst hij; simp [qv, Matrix.single_apply]
    · simp [qv, Matrix.single_apply, Pi.single_apply, hij, Ne.symm hij]
  have qv0 : ∀ k : Fin n, qv ((0 : Matrix (Fin n) (Fin g) ℚ) k) = 0 := by
    intro k; funext j; simp [qv]
  have hs0 : ∀ (k : Fin n) (i : Fin g) (l : Fin n), l ≠ k → (Matrix.single k i (1 : ℚ)) l = 0 := by
    intro k i l hl; funext j; simp [Matrix.single_apply, hl, Ne.symm hl]
  have fix₁ : ∀ k i, cexp (2 * Real.pi * I * c₁ i) • heisS (Matrix.single k i 1) 0 (ω v) = ω v := by
    intro k i
    have := heis_fix idx hs hn hv hψSB hx₀ hh₀ hτ₀ e1₀ e2₀ (hbmem (Sum.inl i)) k
      (a := Matrix.single k i 1) (b := 0) (fun l hl => ⟨hs0 k i l hl, rfl⟩)
      (by rw [(hcol₀ i).1, qs, qv0, Matrix.mulVec_zero, add_zero])
    rwa [he₁ i] at this
  have fix₂ : ∀ k i, cexp (2 * Real.pi * I * c₂ i) • heisS 0 (Matrix.single k i 1) (ω v) = ω v := by
    intro k i
    have := heis_fix idx hs hn hv hψSB hx₀ hh₀ hτ₀ e1₀ e2₀ (hbmem (Sum.inr i)) k
      (a := 0) (b := Matrix.single k i 1) (fun l hl => ⟨rfl, hs0 k i l hl⟩)
      (by rw [(hcol₀ i).2, qs, qv0, zero_add])
    rwa [he₂ i] at this
  obtain ⟨C, hC⟩ := eq_smul_chi (ω v) c₁ c₂ hc₁ fix₁ fix₂
  have hC0 : C ≠ 0 := by
    rintro rfl
    have hψ0 : ω v = 0 := by rw [hC, zero_smul]
    have h00 : thA X bas idx v x₀ = thA X bas idx 0 x₀ := by
      rw [← e1₀, hψ0]; funext z; simp [thA, can, thS]
    have hv0 := UnAct.eq_of_thA_eq idx hs hx₀ hv.1 isSB_zero h00
    have h1 := hv.2.1
    rw [hv0] at h1
    simp [ip, haar, haarAt] at h1
  refine ⟨fun i => ((c₁ i : ℝ) : ℂ), fun i => ((c₂ i : ℝ) : ℂ), C, hC0, ?_, ?_, ?_⟩
  · intro i; rcases hc₁ i with h | h <;> simp [h]
  · intro i; rcases hc₂ i with h | h <;> simp [h]
  intro x hx h τ hh hτ
  obtain ⟨hhu, hτS, hh', hτ', -⟩ := periods_spB idx hs hb hx hh hτ
  have e1 : can h τ (ω v) = thA X bas idx v x := by
    rw [thA_eq_can, hτ', hh', can_trans hσ hT (UnAct.tauMat_mem (idx := idx) hs hx)]
  have e2 : hf h τ = Dict.hx X bas idx x := by
    rw [hx_eq_hf, hτ', hh', hf_trans hσ (UnAct.tauMat_mem (idx := idx) hs hx)]
  refine ⟨hhu, hτS, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro z w'
    rw [← e2, map_im_inv]
    rfl
  · rw [he₁ i]; simp only [Complex.ofReal_ratCast]
  · rw [he₂ i]; simp only [Complex.ofReal_ratCast]
  · intro z
    rw [← e1, hC, can_smul]
    simp only [can, map_im_inv]
    rw [CharLink.thS_chi _ _ hτS.2, Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib]
    ring
end GlobalTheory.Dict.VacForm
