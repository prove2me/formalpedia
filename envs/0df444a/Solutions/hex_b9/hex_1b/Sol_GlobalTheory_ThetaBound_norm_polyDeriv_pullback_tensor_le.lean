-- Prove2me | solution 1 for GlobalTheory.ThetaBound.norm_polyDeriv_pullback_tensor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:11.905173+00:00
-- url     : https://prove2.me/submissions/cae5dc4d-da37-4b43-a6af-adf72988801f

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_64.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormSqPullbackTensorEqProd
import Theorems.hex_4e.hex_0e.Thm_GlobalTheory_ThetaBound_l2NormSq_nonneg_gaussianTorus
import Theorems.hex_0d.hex_7e.Thm_GlobalTheory_ThetaBound_norm_polyDeriv_U_le
import Theorems.hex_fe.hex_36.Thm_GlobalTheory_ThetaBound_oneColumn_l2Norm_eq_torus
import Theorems.hex_d2.hex_3c.Thm_GlobalTheory_ThetaBound_diagonal_pointwiseNormSq_le_l2
import Theorems.hex_d5.hex_e8.Thm_GlobalTheory_ThetaBound_differentiable_pullback_tensor
import Theorems.hex_e0.hex_cc.Thm_GlobalTheory_ThetaBound_pointwiseNormSq_pullback_tensor_eq_prod
import Theorems.hex_20.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_pointwiseNormSq_pullback_tensor_eq_prod
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory
open GlobalTheory.ThetaBound
open TensorLat
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ThetaBound
theorem _root_.solution (X : PT E) {q n : ℕ} {π : Vsp X.dim →ₗ[ℂ] Vsp X.dim}
    (hπ : ∀ v w, Hf (π v) (π w) = q * Hf v w) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    {lam : ℝ} (hlam : 0 < lam) (hmin : ∀ x ∈ X.L, x ≠ 0 → lam ≤ ‖x‖)
    (P : MvPolynomial (Letter n X.dim) ℂ) (a : ℕ) (hP : P.IsHomogeneous a)
    (b : Fin n → Vsp X.dim) :
    ‖polyDeriv P dir (X.U q b (s0 X π s)) 0‖ ≤
      (∑ m ∈ P.support, ‖P.coeff m‖) * (q * Real.pi * Real.exp 1 * a) ^ ((a : ℝ) / 2) *
        (Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * Fintype.card (Idx X.dim)) /
          (Real.sqrt Real.pi * lam)) ^ Fintype.card (Idx X.dim)) ^ n *
        Real.sqrt (X.l2 1 s) ^ n := by
  set C : ℝ := Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * Fintype.card (Idx X.dim)) /
    (Real.sqrt Real.pi * lam)) ^ Fintype.card (Idx X.dim) with hC
  have hC0 : 0 ≤ C := by positivity
  have hl : 0 ≤ X.l2 1 s := by rw [← oneColumn_l2Norm_eq_torus]; exact l2NormSq_nonneg_gaussianTorus _ _ _
  have h := norm_polyDeriv_U_le X q (s0 X π s) (differentiable_pullback_tensor X π hs.1)
    ((C ^ n * Real.sqrt (X.l2 1 s) ^ n) ^ 2) (fun v => by
      rw [pointwiseNormSq_pullback_tensor_eq_prod X hπ]
      calc ∏ k, X.ptN2 1 s (fun _ => π (v k)) ≤ ∏ _k : Fin n, C ^ 2 * X.l2 1 s :=
            Finset.prod_le_prod (fun k _ => by unfold PT.ptN2; positivity)
              fun k _ => diagonal_pointwiseNormSq_le_l2 X hs hlam hmin _
        _ = _ := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, ← pow_mul,
              mul_comm n 2, pow_mul, mul_pow C, Real.sq_sqrt hl]) P a hP b
  rw [Real.sqrt_sq (by positivity)] at h
  refine h.trans_eq ?_
  ring
end GlobalTheory.ThetaBound
