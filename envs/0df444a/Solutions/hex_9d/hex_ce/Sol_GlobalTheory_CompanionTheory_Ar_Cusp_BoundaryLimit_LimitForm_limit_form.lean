-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm.limit_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:18.450124+00:00
-- url     : https://prove2.me/submissions/7cba9cc0-2712-4f84-9f5e-bb9560a29476

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_ca.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairing
import Theorems.hex_5c.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_compInv_facts
import Theorems.hex_4e.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_rel_im
import Theorems.hex_47.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_pr_int
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_limitForm_period_symm
import Theorems.hex_f7.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_LimitForm_lower_center
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_zero
import Theorems.hex_35.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_form_coords
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_uCo_mk
import Theorems.hex_7e.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_vCo_mk
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a4.hex_e0.Thm_GlobalTheory_T_riemann_form_hermitian_lattice
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
theorem _root_.solution : ∀ (n a g : ℕ) (Λ : Type) [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c ρ : ℝ) (Pr : Matrix (Fin g) (Fin g) ℝ), IsChart L bas A T0 B c ρ → IsKerProj (∑ j, B j) Pr → (chartQ Pr A T0 0).IsHermitian ∧ (∀ x x' : chartW bas B, (chartPer bas A T0 B x ⬝ᵥ chartQ Pr A T0 0 *ᵥ star (chartPer bas A T0 B x')).im = L.E x x') ∧ (∀ x : chartW bas B, (∀ x' : chartW bas B, L.E x x' = 0) → chartQ Pr A T0 0 *ᵥ star (chartPer bas A T0 B x) = 0) ∧ ∀ v : Fin g → ℂ, 0 ≤ (v ⬝ᵥ chartQ Pr A T0 0 *ᵥ star v).re ∧ ((v ⬝ᵥ chartQ Pr A T0 0 *ᵥ star v).re = 0 → v ∈ Submodule.span ℂ {p | ∃ x : chartW bas B, (∀ x' : chartW bas B, L.E x x' = 0) ∧ p = chartPer bas A T0 B x}) := by
  intro n a g Λ _ L bas A T0 B c ρ Pr h hP
  classical
  have hSR : (∑ j, B j).map (fun x : ℤ => (x : ℝ)) = ∑ j, (B j).map (fun x : ℤ => (x : ℝ)) := by
    ext p q
    simp [Matrix.sum_apply]
  have hSPSD : ((∑ j, B j).map (fun x : ℤ => (x : ℝ))).PosSemidef := by
    rw [hSR]
    exact posSemidef_sum _ fun j _ => h.B_psd j
  have hST : (∑ j, B j)ᵀ = ∑ j, B j := GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef hSPSD
  have hPkeep := hP
  obtain ⟨hPP, hPT, hker⟩ := hP
  have hτ : (T0 0)ᵀ = T0 0 := limitForm_period_symm h
  have hYT : ((T0 0).map Complex.im)ᵀ = (T0 0).map Complex.im := by
    rw [← Matrix.transpose_map, hτ]
  have hlow := lower_center h
  obtain ⟨hGT, hGY⟩ := compInv_facts Pr ((T0 0).map Complex.im) hPP hPT hYT c h.c_pos
    (fun v hv => hlow v ((hker v).2 hv))
  have hGCh : ((compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hGT i) j
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have hdet : IsUnit (A 0).det := Ne.isUnit h.A_det
  have hdetH : IsUnit ((A 0)ᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact Ne.isUnit (star_ne_zero.2 h.A_det)
  have hdetT : IsUnit ((A 0)ᵀ).det := by
    rw [Matrix.det_transpose]; exact hdet
  have hQh : (chartQ Pr A T0 0).IsHermitian := by
    have h1 := Matrix.isHermitian_mul_mul_conjTranspose (A 0)⁻¹ hGCh
    rw [Matrix.conjTranspose_nonsing_inv] at h1
    exact h1
  have hQ2 : A 0 * chartQ Pr A T0 0 * (A 0)ᴴ =
      (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) := by
    simp only [chartQ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetH, mul_one]
  have hconj : ∀ y y' : Fin g → ℂ, ((A 0)ᵀ *ᵥ y) ⬝ᵥ chartQ Pr A T0 0 *ᵥ star ((A 0)ᵀ *ᵥ y') =
      y ⬝ᵥ (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) *ᵥ star y' := by
    intro y y'
    rw [← hQ2, Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.star_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hform := form_coords bas L.E h.form L.alt
  have hWmem : ∀ x, x ∈ chartW bas B ↔ (∑ j, B j) *ᵥ vCo bas x = 0 := by
    intro x
    simp only [chartW, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hmk : ∀ (u v : Fin g → ℤ), (∑ j, B j) *ᵥ v = 0 → mk bas u v ∈ chartW bas B := by
    intro u v hv
    rw [hWmem, vCo_mk]; exact hv
  have hper : ∀ x : chartW bas B, chartPer bas A T0 B x =
      (A 0)ᵀ *ᵥ (cst (uCo bas (x : Λ)) + T0 0 *ᵥ cst (vCo bas (x : Λ))) := fun x => rfl
  have hcast : ∀ v : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 →
      Pr *ᵥ (fun k => (v k : ℝ)) = fun k => (v k : ℝ) := by
    intro v hv
    refine (hker _).1 ?_
    funext k
    have := congrFun hv k
    simp only [mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at this ⊢
    exact_mod_cast this
  have hrel : ∀ u u' v v' : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 → (∑ j, B j) *ᵥ v' = 0 →
      (((fun k => (u k : ℂ)) + T0 0 *ᵥ (fun k => (v k : ℂ))) ⬝ᵥ
        (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) *ᵥ
        star ((fun k => (u' k : ℂ)) + T0 0 *ᵥ (fun k => (v' k : ℂ)))).im =
        ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ) := fun u u' v v' hv hv' =>
    rel_im (T0 0) hτ _ Pr hGT hGY u u' v v' (hcast v hv) (hcast v' hv')
  have hrad : ∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 → u ⬝ᵥ v = 0) →
      ∀ x' : chartW bas B, L.E (mk bas u 0) x' = 0 := by
    intro u hu x'
    rw [hform, vCo_mk, uCo_mk, hu _ ((hWmem _).1 x'.2)]
    simp
  have hkerG : ∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 → u ⬝ᵥ v = 0) →
      (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) *ᵥ (fun k => (u k : ℂ)) = 0 := by
    intro u hu
    have h1 := pr_int (∑ j, B j) Pr hPkeep hST u hu
    have h2 : compInv Pr ((T0 0).map Complex.im) *ᵥ (fun k => (u k : ℝ)) = 0 := by
      simp only [compInv]
      rw [← Matrix.mulVec_mulVec, h1, mulVec_zero]
    funext k
    have h3 := congrFun h2 k
    simp only [mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at h3 ⊢
    exact_mod_cast h3
  refine ⟨hQh, fun x x' => ?_, fun x hx => ?_, fun v => ?_⟩
  · rw [hper, hper, hconj, hform]
    have h1 := hrel (uCo bas (x : Λ)) (uCo bas (x' : Λ)) (vCo bas (x : Λ)) (vCo bas (x' : Λ))
      ((hWmem _).1 x.2) ((hWmem _).1 x'.2)
    exact h1
  · have hv0 : vCo bas (x : Λ) = 0 := by
      funext i
      have h1 := hx ⟨mk bas (Pi.single i 1) 0, hmk _ _ (by simp)⟩
      rw [hform] at h1
      simpa [vCo_mk, uCo_mk] using h1
    have hu : ∀ v : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 → uCo bas (x : Λ) ⬝ᵥ v = 0 := by
      intro v hv
      have h1 := hx ⟨mk bas 0 v, hmk _ _ hv⟩
      rw [hform] at h1
      simpa [vCo_mk, uCo_mk, hv0] using h1
    have h2 : star ((A 0)ᵀ *ᵥ cst (uCo bas (x : Λ))) = (A 0)ᴴ *ᵥ cst (uCo bas (x : Λ)) := by
      funext i
      simp [cst, mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum]
    rw [hper, hv0, cst_zero, mulVec_zero, add_zero, h2]
    simp only [chartQ]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ ((A 0)ᴴ)⁻¹,
      Matrix.nonsing_inv_mul _ hdetH, Matrix.one_mulVec]
    have h3 := hkerG _ hu
    have h4 : (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) *ᵥ
        cst (uCo bas (x : Λ)) = 0 := h3
    rw [h4, mulVec_zero]
  · set y : Fin g → ℂ := ((A 0)ᵀ)⁻¹ *ᵥ v with hy
    have hvy : (A 0)ᵀ *ᵥ y = v := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
    obtain ⟨f1, -, f3⟩ := GlobalTheory.T.riemann_form_hermitian_lattice g (∑ j, B j) (T0 0) _ c h.c_pos hSPSD hτ hlow hGCh hrel
      hkerG y
    have hval : v ⬝ᵥ chartQ Pr A T0 0 *ᵥ star v =
        y ⬝ᵥ (compInv Pr ((T0 0).map Complex.im)).map (fun x : ℝ => (x : ℂ)) *ᵥ star y := by
      rw [← hconj, hvy]
    rw [hval]
    refine ⟨f1, fun h0 => ?_⟩
    have h1 := f3 h0
    rw [← hvy]
    have h2 := Submodule.mem_map_of_mem (f := ((A 0)ᵀ).mulVecLin) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨⟨mk bas u 0, hmk u 0 (by simp)⟩, fun x' => hrad u hu x', ?_⟩
    rw [hper]
    simp only [uCo_mk, vCo_mk, cst_zero, mulVec_zero, add_zero]
    rfl
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.LimitForm
