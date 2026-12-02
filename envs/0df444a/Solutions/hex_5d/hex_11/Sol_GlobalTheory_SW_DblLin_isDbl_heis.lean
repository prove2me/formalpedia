-- Prove2me | solution 1 for GlobalTheory.SW.DblLin.isDbl_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:32:07.845253+00:00
-- url     : https://prove2.me/submissions/856cbce3-2051-4145-8855-3cda1f9c53a9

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
import Theorems.hex_46.hex_c1.Thm_GlobalTheory_SW_DblLin_dblz_row
import Theorems.hex_f4.hex_f7.Thm_P2M_GlobalTheory_SW_DblLin_dblz__row_d1779f750659
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_SW_DblLin_cz_per
import Theorems.hex_92.hex_02.Thm_GlobalTheory_SW_DblLin_expo_row
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_T_hermitianHeisenbergOperator_laws
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_ThFr_hermForm_Hm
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
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {φ₁ φ₂ : TF n g} (hφ₁ : IsSB φ₁)
    (hφ₂ : IsSB φ₂) {ψ : Matrix (Fin n) (Fin r) E → ℂ} (hψ : IsSB ψ)
    (h : IsDbl X bas idx φ₁ φ₂ ψ) (y₁ y₂ : Matrix (Fin n) (Fin r) E) :
    IsDbl X bas idx (heisG X bas y₁ φ₁) (heisG X bas y₂ φ₂)
      (heisH (y₁ - y₂) ((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)) ψ) := by
  intro x₁ h₁ x₂ h₂ z w
  obtain ⟨hΨ, hZ, -⟩ := dblZ_mem_Hn E r X x₁ h₁ x₂ h₂
  have hG := (heisG_laws E r X g bas idx n hs hn).2.2.2
  have h' := h x₁ h₁ x₂ h₂ (fun k => z k + per X x₁ (y₁ k) ∘ idx)
    (fun k => w k + star (per X x₂ (y₂ k) ∘ idx))
  have a1 : dblz X idx x₁ x₂ (fun k => z k + per X x₁ (y₁ k) ∘ idx)
      (fun k => w k + star (per X x₂ (y₂ k) ∘ idx)) = fun τ => dblz X idx x₁ x₂ z w τ +
        (((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)).map τ.1).map conj +
        ((y₁ - y₂).map τ.1).map conj * (dblZ X x₁ x₂ τ)ᵀ := by
    funext τ k
    rw [dblz_row, ← Prod.mk_add_mk, map_add, (cz_per idx hs h₁ h₂ _ _ _).1, ← add_assoc]
    funext a
    simp only [Matrix.add_apply, Pi.add_apply, mul_apply, mulVec, dotProduct,
      mul_comm (dblZ _ _ _ _ _ _)]
    rfl
  have a2 : dblz' X idx x₁ x₂ (fun k => z k + per X x₁ (y₁ k) ∘ idx)
      (fun k => w k + star (per X x₂ (y₂ k) ∘ idx)) = fun τ => dblz' X idx x₁ x₂ z w τ +
        ((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)).map τ.1 + (y₁ - y₂).map τ.1 * dblZ X x₁ x₂ τ := by
    funext τ k
    rw [dblz'_row, ← Prod.mk_add_mk, map_add, (cz_per idx hs h₁ h₂ _ _ _).2, ← add_assoc]
    rfl
  have a3 : (fun k i => conj ((w k + star (per X x₂ (y₂ k) ∘ idx)) i)) =
      fun k => (fun i => conj (w k i)) + per X x₂ (y₂ k) ∘ idx := by
    funext k i; simp
  rw [a1, a2, a3] at h'
  rw [(hG y₁ φ₁ hφ₁).2.2.2.2 x₁ h₁, (hG y₂ φ₂ hφ₂).2.2.2.2 x₂ h₂,
    (GlobalTheory.T.hermitianHeisenbergOperator_laws E X.Ψ hΨ n r hn _ _ ψ hψ).2.1 _ hZ, map_mul, mul_mul_mul_comm, h',
    ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [kZero, Finset.prod_mul_distrib, ← Complex.exp_sum, ← exp_conj]
  rw [mul_left_comm, mul_assoc (Finset.prod _ _), ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun (k : Fin n) _ =>
    expo_row idx hs h₁ h₂ (y₁ k) (y₂ k) (z k) (w k)
  simp only [Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n))), ← Finset.mul_sum,
    hermForm_Hm, ← map_sum, ← Rat.cast_sum] at e
  simp only [← Finset.mul_sum, map_neg, map_mul, conj_ofReal, expo]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset X.Ψ))]
  exact (by intro _ _ _ _ _ _ h; rw [h]; ring : ∀ a b c d e f : ℂ,
    f = a + b + c + 2 * I * d + I * e →
      -(π * a) + -(π * b) + π * f = π * c + (2 * π * I * d + π * I * e)) _ _ _ _ _ _ e
end GlobalTheory.SW.DblLin
