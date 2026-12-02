-- Prove2me | solution 1 for GlobalTheory.SW.DblEx.can_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:14:14.739654+00:00
-- url     : https://prove2.me/submissions/cf48dfdb-5346-4f21-93f7-3fc1142d974c

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Definitions.hex_c3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThHEqThSDictionary
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticActionOfPeriodLatticeMapStatement
import Definitions.hex_a1.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelThetaMulConjEqBlockThetaStatement
import Definitions.hex_c9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticDoubledHermitianCoordinatesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianQuadFormRationalCoordsHermitianStatement
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoordsStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_SW_DblEx_thS_reindex
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_SW_DblEx_isSB_reindex
import Theorems.hex_71.hex_74.Thm_GlobalTheory_T_canonicalThetaExponent_symplectic_invariant
import Theorems.hex_86.hex_03.Thm_GlobalTheory_T_exists_symplectic_action_of_period_lattice_map
import Theorems.hex_57.hex_6b.Thm_GlobalTheory_T_symplecticSiegelAction_mem_upperHalfSpace_and_cocycle
import Theorems.hex_ed.hex_93.Thm_P2M_GlobalTheory_T_exists_weil_of_symplectic__5d7707bdca5b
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblEx
namespace GlobalTheory.SW.DblEx
theorem _root_.solution {κ ι ι' : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (F : ((ι → ℚ) × (ι → ℚ)) →ₗ[ℚ] ((ι' → ℚ) × (ι' → ℚ)))
    (hF : ∀ u v, (F u).1 ⬝ᵥ (F v).2 - (F u).2 ⬝ᵥ (F v).1 = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1)
    (hκ : Even (Fintype.card κ)) {φ : Matrix κ ι ℚ → ℂ} (hφ : IsSB φ) :
    ∃ ψ : Matrix κ ι' ℚ → ℂ, IsSB ψ ∧ ∀ τ ∈ Siegel ι, ∀ (τ' : Matrix ι' ι' ℂ) (M : Matrix ι' ι ℂ),
      τ'.IsSymm → (∀ u, M *ᵥ (qv u.1 + τ *ᵥ qv u.2) = qv (F u).1 + τ' *ᵥ qv (F u).2) →
      ∀ ζ : κ → ι → ℂ,
        cexp (π / 2 * ∑ k, ζ k ⬝ᵥ (τ.map fun t => (t.im : ℂ))⁻¹ *ᵥ ζ k) * thS φ τ ζ =
          (M.submatrix e id).det ^ (Fintype.card κ / 2) *
            cexp (π / 2 * ∑ k, (M *ᵥ ζ k) ⬝ᵥ (τ'.map fun t => (t.im : ℂ))⁻¹ *ᵥ (M *ᵥ ζ k)) *
              thS ψ τ' fun k => M *ᵥ ζ k := by
  let R : ((ι' → ℚ) × (ι' → ℚ)) →ₗ[ℚ] ((ι → ℚ) × (ι → ℚ)) :=
    (LinearMap.funLeft ℚ ℚ e).prodMap (LinearMap.funLeft ℚ ℚ e)
  have hd : ∀ a b : ι' → ℚ, (a ∘ e) ⬝ᵥ (b ∘ e) = a ⬝ᵥ b := fun a b => e.sum_comp fun i => a i * b i
  obtain ⟨σ, hσ, H⟩ := GlobalTheory.T.exists_symplectic_action_of_period_lattice_map ι (R ∘ₗ F) (fun u v => by
    rw [← hF u v, ← hd, ← hd (F u).2]; rfl)
  obtain ⟨ω, hω⟩ := GlobalTheory.T.exists_weil_of_symplectic' κ ι σ hκ hσ
  obtain ⟨h1, h2, -⟩ := hω φ hφ
  refine ⟨_, isSB_reindex e h1, fun τ hτ τ' M hs hM ζ => ?_⟩
  obtain ⟨e1, e2⟩ := H τ hτ (τ'.submatrix e e) (M.submatrix e id) (hs.submatrix e) (fun u => by
    have := congrArg (· ∘ e) (hM u)
    funext i
    have h3 := congrFun (hM u) (e i)
    simp only [Pi.add_apply, mulVec, dotProduct, ← e.sum_comp] at h3 ⊢
    exact h3)
  have hD := (GlobalTheory.T.symplecticSiegelAction_mem_upperHalfSpace_and_cocycle ι σ hσ τ hτ).1
  have hζ : ∀ k, (M *ᵥ ζ k) ∘ e = ζ k ᵥ* (spDen σ τ)⁻¹ := fun k => by
    rw [← mulVec_transpose, ← e2]; rfl
  have hq : ∀ k, (M *ᵥ ζ k) ⬝ᵥ (τ'.map fun t => (t.im : ℂ))⁻¹ *ᵥ (M *ᵥ ζ k) =
      (ζ k ᵥ* (spDen σ τ)⁻¹) ⬝ᵥ ((spAct σ τ).map fun z => (z.im : ℂ))⁻¹ *ᵥ
        (ζ k ᵥ* (spDen σ τ)⁻¹) := fun k => by
    rw [← hζ, ← e1, ← submatrix_map, inv_submatrix_equiv]
    simp only [mulVec, dotProduct, ← e.sum_comp]
    rfl
  rw [thS_reindex, e2, e1]
  simp only [hζ, hq]
  rw [h2 τ hτ ζ, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  simp only [← GlobalTheory.T.canonicalThetaExponent_symplectic_invariant ι σ hσ τ hτ, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
    Complex.exp_add]
  have : (π / 2 * (2 * I * ∑ k, ζ k ⬝ᵥ ((spDen σ τ)⁻¹ * qm σ.toBlocks₂₁) *ᵥ ζ k) : ℂ) =
      π * I * ∑ k, ζ k ⬝ᵥ ((spDen σ τ)⁻¹ * qm σ.toBlocks₂₁) *ᵥ ζ k := by ring
  rw [this, inv_pow]
  field_simp
end GlobalTheory.SW.DblEx
