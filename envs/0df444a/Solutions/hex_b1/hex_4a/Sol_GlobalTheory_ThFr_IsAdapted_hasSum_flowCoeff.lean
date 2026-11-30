-- Prove2me | solution 1 for GlobalTheory.ThFr.IsAdapted.hasSum_flowCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:04.70463+00:00
-- url     : https://prove2.me/submissions/bcf8429c-fca9-42d0-b7a7-1a334e380c14

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_b8.hex_11.Thm_GlobalTheory_ThFr_dot_sum_cuspMat
import Theorems.hex_9b.hex_c1.Thm_GlobalTheory_ThFr_IsAdapted_hMat_flow
import Theorems.hex_ec.hex_b5.Thm_GlobalTheory_ThFr_IsAdapted_splitMat_flow
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_ThFr_IsAdapted_tauMat_flow
import Theorems.hex_17.hex_89.Thm_GlobalTheory_ThFr_differentiable_prod_gauss
import Theorems.hex_d1.hex_96.Thm_GlobalTheory_ThFr_differentiable_mulVec_col
import Theorems.hex_8e.hex_c5.Thm_GlobalTheory_CanTh_hasSum_polyDeriv_mul_prod_add_matrix
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
namespace GlobalTheory.ThFr
namespace IsAdapted
theorem _root_.solution (hξ : X.IsIso ξ) (n : ℕ) (a b : Fin n → Fin g → ℝ)
    {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)} (hP : Harm.IsHarmonic P) {y : Frame X.Ψ r}
    (hy : y ∈ X.dom) {s : X.Ψ → ℂ} (hys : X.flow ξ s y ∈ X.dom) :
    HasSum (fun m : Fin n → Fin g → ℤ => flowCoeff X hr bas idx n a b P y m *
        cexp (4 * Real.pi * I * ∑ τ,
          (((∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) τ : ℝ) : ℂ) * s τ))
      (thFr X hr bas idx n a b P (X.flow ξ s y)) := by
  have hd := CanTh.mem_thetaDomain (tauMat_im_posDef idx hs hys)
  rw [hA.tauMat_flow hs idx hξ s hy] at hd
  rw [thFr_eq_splitMat idx hs hys hr n a b hP, hA.hMat_flow hs idx hξ, hA.splitMat_flow hs idx hξ,
    hA.tauMat_flow hs idx hξ s hy]
  simp only [Finset.prod_mul_distrib]
  have H := (CanTh.hasSum_polyDeriv_mul_prod_add_matrix (τ := fun _ => tauMat X bas idx y)
    (differentiable_prod_gauss (splitMat X bas idx y))
    (differentiable_mulVec_col (hMat X bas idx y)) (fun _ => hd) a b P (letterDir X hr idx)
    0).mul_left ((hMat X bas idx y).det ^ (n / 2))
  refine (congrArg (HasSum · _) (funext fun m => ?_)).mpr H
  rw [flowCoeff, mul_assoc]
  congr 3
  have h (k) : ((fun i => (m k i : ℂ)) + fun i => (a k i : ℂ)) =
      fun i => (((m k i : ℝ) + a k i : ℝ) : ℂ) := by
    funext i; simp
  simp only [h, dot_sum_cuspMat, Finset.sum_apply, ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.mul_sum]
  ring
end IsAdapted
end GlobalTheory.ThFr
