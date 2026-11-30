-- Prove2me | solution 1 for GlobalTheory.PerFlow.block_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:41:11.606698+00:00
-- url     : https://prove2.me/submissions/0cc0a317-df11-4ea0-a2ae-49f69fd75478

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
import Definitions.hex_ed.hex_9d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MmatMulVec
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Theorems.hex_1e.hex_dd.Thm_GlobalTheory_PerFlow_perFr_mem
import Theorems.hex_e5.hex_c4.Thm_GlobalTheory_PerFlow_perFr_conj
import Theorems.hex_0c.hex_bb.Thm_GlobalTheory_PerFlow_blockEquiv_inr
import Theorems.hex_0c.hex_e4.Thm_GlobalTheory_PerFlow_blk_mul
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_PerFlow_blk_one
import Theorems.hex_0f.hex_9a.Thm_GlobalTheory_PerFlow_blk_mulVec_inr
import Theorems.hex_31.hex_65.Thm_GlobalTheory_PerFlow_col_mul_blk
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_mem_dom_of_gramPos
import Theorems.hex_97.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_apply
import Theorems.hex_f9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_posDef
import Theorems.hex_7a.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_left
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_ea.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_left
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
import Theorems.hex_c6.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sum_left
import Theorems.hex_3e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sum_right
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.PerFlow
open Matrix
open scoped ComplexConjugate ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.PerFlow
theorem _root_.solution (x : Frame X.Ψ r) (hx : x ∈ X.dom)
    (A : X.Ψ → Matrix (Fin (r - X.p0)) (Fin (r - X.p0)) ℂ)
    (B : X.Ψ → Matrix (Fin X.p0) (Fin X.p0) ℂ) (hA : ∀ τ, (A τ).det ≠ 0) (hB : ∀ τ, (B τ).det ≠ 0) :
    ∃ x' ∈ X.dom, ∀ (v : Fin r → E) (τ : X.Ψ),
      (∀ i : Fin (r - X.p0), perFr X x' v τ.1 i = ∑ k, A τ i k * perFr X x v τ.1 k) ∧
      ∀ i : Fin X.p0, perFr X x' v (conjEmb τ.1) i = ∑ k, B τ i k * perFr X x v (conjEmb τ.1) k := by
  let P : X.Ψ → Matrix (Fin X.p0) (Fin X.p0) ℂ :=
    fun τ => ((B τ).submatrix Fin.revPerm Fin.revPerm)ᵀ
  have hP : ∀ τ, (P τ).det ≠ 0 := fun τ => by
    simp only [P, det_transpose, det_submatrix_equiv_self]; exact hB τ
  let x' : Frame X.Ψ r := fun τ => (mat x τ * blk X (P τ) (A τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ)
  have hm : ∀ τ, mat x' τ = mat x τ * blk X (P τ) (A τ)⁻¹ := fun τ => rfl
  have hone : ∀ τ, blk X (P τ) (A τ)⁻¹ * blk X (P τ)⁻¹ (A τ) = 1 := fun τ => by
    rw [blk_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hP τ)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA τ)), blk_one]
  have hcol : ∀ τ j, X.colP x' τ j = ∑ k, P τ k j • X.colP x τ k := fun τ j => by
    unfold Data.colP
    rw [hm, col_mul_blk]
  refine ⟨x', AR.Up.ExF.mem_dom_of_gramPos X fun τ => ⟨?_, ?_⟩, fun v τ => ⟨fun i => ?_, fun i => ?_⟩⟩
  · rw [hm, det_mul]
    refine mul_ne_zero (hx τ).1 fun h0 => ?_
    have := congrArg det (hone τ)
    rw [det_mul, h0] at this
    simp at this
  · have hg : X.gramPos x' τ = (P τ)ᵀ * X.gramPos x τ * ((P τ)ᵀ)ᴴ := by
      ext a b
      rw [Data.gramPos_apply, hcol, hcol, hermC_sum_right]
      simp only [Matrix.mul_apply, hermC_smul_right, hermC_sum_left, hermC_smul_left,
        conjTranspose_apply, transpose_apply, Data.gramPos_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hg]
    refine (X.gramPos_posDef hx τ).mul_mul_conjTranspose_same ?_
    exact Matrix.vecMul_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by rw [det_transpose]; exact hP τ)))
  · have hlt : ∀ k : Fin (r - X.p0), X.p0 + k < r := fun k => by have := k.2; omega
    have hidx : ∀ k : Fin (r - X.p0), (⟨X.p0 + k, hlt k⟩ : Fin r) = blockEquiv X (.inr k) :=
      fun k => Fin.ext (blockEquiv_inr X k).symm
    simp only [perFr_mem, dif_pos (hlt _), hidx]
    rw [hm, Matrix.mul_inv_rev, inv_eq_right_inv (hone τ), ← mulVec_mulVec, blk_mulVec_inr]
  · have hr : ∀ (y : Frame X.Ψ r) (k : Fin X.p0), perFr X y v (conjEmb τ.1) k =
        hermC τ.1 X.Gm (X.colP y τ k.rev) (Data.emb τ.1 v) := fun y k =>
      perFr_conj X y v τ k (Fin.castLE X.p0_le k.rev) (by simp [Fin.val_rev]; omega)
    simp only [hr]
    rw [hcol, hermC_sum_left, ← Equiv.sum_comp Fin.revPerm]
    simp [P, hermC_smul_left]
end GlobalTheory.PerFlow
