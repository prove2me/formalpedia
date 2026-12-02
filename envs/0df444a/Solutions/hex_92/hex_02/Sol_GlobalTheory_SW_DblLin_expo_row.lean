-- Prove2me | solution 1 for GlobalTheory.SW.DblLin.expo_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:27:42.106275+00:00
-- url     : https://prove2.me/submissions/11d130a6-eb87-4389-97a6-7bf92c9a3682

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenberg
import Theorems.hex_50.hex_1b.Thm_GlobalTheory_SW_DblLin_gauss_per
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_SW_DblLin_cz_per
import Theorems.hex_7a.hex_f3.Thm_GlobalTheory_SW_DblLin_trace_pair
import Theorems.hex_c4.hex_84.Thm_GlobalTheory_SW_DblLin_hD_eq
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_97.hex_e6.Thm_GlobalTheory_ThFr_Hm_isHermitian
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
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblLin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblLin
theorem _root_.solution (hs : IsSympl X bas) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (y₁ y₂ : Fin r → E) (z w : Fin g → ℂ) :
    ∑ τ, cz' X idx x₁ x₂ τ (z + per X x₁ y₁ ∘ idx, w + star (per X x₂ y₂ ∘ idx)) ⬝ᵥ
      (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ
        cz X idx x₁ x₂ τ (z + per X x₁ y₁ ∘ idx, w + star (per X x₂ y₂ ∘ idx)) =
    hermForm (Hm X bas idx x₁) (z + (1 / 2 : ℂ) • (per X x₁ y₁ ∘ idx)) (per X x₁ y₁ ∘ idx) +
      conj (hermForm (Hm X bas idx x₂) (star w + (1 / 2 : ℂ) • (per X x₂ y₂ ∘ idx))
        (per X x₂ y₂ ∘ idx)) +
      ∑ τ, cz' X idx x₁ x₂ τ (z, w) ⬝ᵥ (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ cz X idx x₁ x₂ τ (z, w) +
      2 * I * ∑ τ : X.Ψ, (Data.emb τ.1 (y₁ - y₂) ⬝ᵥ dblZ X x₁ x₂ τ *ᵥ star (Data.emb τ.1 (y₁ - y₂)) +
        Data.emb τ.1 (y₁ - y₂) ⬝ᵥ cz X idx x₁ x₂ τ (z, w) +
        cz' X idx x₁ x₂ τ (z, w) ⬝ᵥ star (Data.emb τ.1 (y₁ - y₂))) +
      I * ((Algebra.trace ℚ E (∑ a, bv X y₁ y₂ a * cc ((y₁ - y₂) a)) : ℚ) : ℂ) := by
  have hZ := (dblZ_mem_Hn E r X x₁ h₁ x₂ h₂).2.1
  have h := hD_eq idx hs h₁ h₂ y₁ y₂
    ((z, w) + (1 / 2 : ℂ) • (per X x₁ y₁ ∘ idx, star (per X x₂ y₂ ∘ idx)))
  have hc : conj (hermForm (Hm X bas idx x₂) (star w + (1 / 2 : ℂ) • (per X x₂ y₂ ∘ idx))
      (per X x₂ y₂ ∘ idx)) = hermForm (Hm X bas idx x₂) (per X x₂ y₂ ∘ idx)
        (star (w + (1 / 2 : ℂ) • star (per X x₂ y₂ ∘ idx))) := by
    have := star_dotProduct_star (Hm X bas idx x₂ *ᵥ star (per X x₂ y₂ ∘ idx))
      (star w + (1 / 2 : ℂ) • (per X x₂ y₂ ∘ idx))
    rw [star_mulVec, (Hm_isHermitian idx hs h₂).eq, ← dotProduct_mulVec, star_star] at this
    refine this.symm.trans ?_
    simp [hermForm]
  rw [hc, trace_pair (X := X), Finset.mul_sum, Finset.mul_sum]
  erw [← h]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Prod.mk_add_mk]
  simp only [map_add, map_smul, (cz_per idx hs h₁ h₂ _ _ _).1, (cz_per idx hs h₁ h₂ _ _ _).2]
  exact gauss_per _ _ (nonsing_inv_mul _ (hZ τ).det_pos.ne'.isUnit) _ _ _ _
end GlobalTheory.SW.DblLin
