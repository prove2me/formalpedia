-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.span_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:31.549135+00:00
-- url     : https://prove2.me/submissions/4edb65b7-e747-4720-a968-fff6f69fa82e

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
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_b2.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_exists_right_inv
import Theorems.hex_28.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_mul
import Theorems.hex_17.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_one
import Theorems.hex_a6.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_kappa_sub
import Theorems.hex_5d.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_S_symm
import Theorems.hex_7b.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_pr_S
import Theorems.hex_89.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_mem_chartW
import Theorems.hex_fd.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_mk_mem
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_zero
import Theorems.hex_35.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_form_coords
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_uCo_mk
import Theorems.hex_7e.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_vCo_mk
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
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
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] {L : Flat.LogPeriods n a g Λ}
  {bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ} {A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {c ρ : ℝ} {Pr : Matrix (Fin g) (Fin g) ℝ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution (hC : IsChart L bas A T0 B c ρ) (hK : IsKerProj (∑ j, B j) Pr) {w : Fin n → ℂ}
    (hw : w ∈ logCover L.a_le) (d : Fin g → ℂ) (hd : κ[Pr] *ᵥ d = 0) :
    (A (expCover a w))ᵀ *ᵥ d ∈ Submodule.span ℂ {u | ∃ x : chartW bas B,
      (∀ x' : chartW bas B, L.E x x' = 0) ∧ u = L.P w x} := by
  have hB := hC.B_psd
  have hform := form_coords bas L.E hC.form L.alt
  obtain ⟨C, hCm⟩ := exists_right_inv hK.1 (pr_S hB hK) hK.2.2
  set S := ∑ j, B j with hS
  have hST : Sᵀ = S := S_symm hB
  have h1 : d = κ[S.map (fun x : ℤ => (x : ℝ))] *ᵥ (κ[C] *ᵥ d) := by
    rw [Matrix.mulVec_mulVec, ← kappa_mul, ← hCm, kappa_sub, kappa_one, Matrix.sub_mulVec,
      Matrix.one_mulVec, hd, sub_zero]
  have h2 : ∀ q : Fin g → ℂ, κ[S.map (fun x : ℤ => (x : ℝ))] *ᵥ q =
      ∑ i, q i • cst (fun k => S k i) := by
    intro q
    funext k
    simp [mulVec, dotProduct, cst, Finset.sum_apply, mul_comm]
  rw [h1, h2]
  have h3 : ∀ f : Fin g → Fin g → ℂ, (A (expCover a w))ᵀ *ᵥ (∑ i, f i) =
      ∑ i, (A (expCover a w))ᵀ *ᵥ f i := fun f =>
    map_sum ((A (expCover a w))ᵀ).mulVecLin f Finset.univ
  rw [h3]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.mulVec_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨mk bas (fun k => S k i) 0, mk_mem _⟩,
    fun x' => ?_, ?_⟩)
  · have hx' := (mem_chartW (x' : Λ)).1 x'.2
    rw [hform]
    simp only [vCo_mk, uCo_mk, zero_dotProduct, zero_sub, neg_eq_zero]
    have h4 := congrFun hx' i
    simp only [mulVec, Pi.zero_apply] at h4
    rw [← h4]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrFun (congrFun hST k) i
    simp only [transpose_apply] at this
    show S k i * _ = S i k * _
    rw [this]
  · rw [hC.per w hw]
    simp [uCo_mk, vCo_mk, cst_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
